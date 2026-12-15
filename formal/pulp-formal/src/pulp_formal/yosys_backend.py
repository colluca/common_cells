# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""The `yosys` backend: SymbiYosys proves each model (`models.py`) in a single step, read by
Yosys with the slang frontend. Combinational designs only.

The sources and the top module are read with their hierarchy kept, which gives each instance
a module of its own, named after its path: `<module>$pf_<model>.<instance path>`. A role is a
`chformal` command on the modules of its instance. The model is then flattened, and its
undefined and undriven bits become free values, chosen independently in each instance.
"""

import os
import re
import shutil

from . import slang
from .backend import Backend
from .models import DEPENDENT
from .report import ERROR, FAILED, PROVEN, TIMEOUT, UNKNOWN
from .util import run_cmd, tool_version

# Commands that turn every $check cell into an $assert, $assume or $cover cell. An initial
# property, e.g. a parameter check in an `initial` block, is triggered at initialization, and
# `chformal -lower` refuses a triggered property until `async2sync` has made its trigger
# part of the first step. The slang frontend refuses an initial property that reads a
# signal, so its condition is a constant. In a design without state, `async2sync` changes
# nothing else.
LOWER_PROPERTIES = ['async2sync', 'chformal -lower']

_CHFORMAL = {'remove': '-remove', 'to_assert': '-assume2assert', 'to_assume': '-assert2assume'}

# How SymbiYosys logs an assertion that a counterexample violates.
_ASSERT_FAILED = re.compile(r'Assert failed in [^:\s]+: (\S+)')


class YosysBackend(Backend):
    name = 'yosys'
    fragments = ('combinational',)

    def versions(self, tools):
        return {'yosys': tool_version(tools['yosys'], '-V'),
                'sby': tool_version(tools['sby'], '--version')}

    def prove(self, job, design, checks, proofs):
        res = {m.name: _prove(job, design, m) for m in checks}
        if all(r['status'] == PROVEN for r in res.values()):
            res.update({m.name: _prove(job, design, m) for m in proofs})
        return res


def _select(model, instance, which):
    """The modules of the properties of `instance` (`which`: own, inner or all)."""
    top = 'pf_' + model
    if instance == '':
        return {'own': top, 'inner': '*${}.*'.format(top), 'all': '*'}[which]
    own, inner = '*${}.{}'.format(top, instance), '*${}.{}.*'.format(top, instance)
    return {'own': own, 'inner': inner, 'all': '{} {} %u'.format(own, inner)}[which]


def _script(job, design, model, top, dependence):
    files = ([design.binds] if model.binds else []) + [top]
    lines = [slang.PLUGIN, slang.read_slang(job.scope['flist'], {}, 'pf_' + model.name, files),
             'proc']
    if model.independent:
        inst, _ = model.independent
        lines.append('setattr -set pf_independent 1 t:$check {} %i'.format(
            _select(model.name, inst, 'own')))
    lines += ['chformal -{} {} {}'.format(r.flavor, _CHFORMAL[r.action],
                                          _select(model.name, r.instance, r.which))
              for r in model.roles]
    lines += ['flatten', 'setundef -undriven -anyseq'] + LOWER_PROPERTIES
    if model.independent:
        # The assumptions in the forward cone of the signals they must not read.
        lines.append('tee -q -o {} select -list w:{}* %co* t:$assume %i a:pf_independent %i'
                     .format(dependence, model.independent[1]))
    return lines


def _prove(job, design, model):
    """Prove `model` with SymbiYosys in <workdir>/<model name>."""
    top = job.workdir / 'pf_{}.sv'.format(model.name)
    top.write_text(model.top)
    wd = job.workdir / model.name
    shutil.rmtree(str(wd), ignore_errors=True)
    dependence = job.workdir / (model.name + '.dependence')
    if dependence.exists():
        dependence.unlink()
    sby_path = job.workdir / (model.name + '.sby')
    sby_path.write_text('\n'.join(
        ['[options]', 'mode ' + ('cover' if model.cover else 'prove'), 'depth 1', '',
         '[engines]', 'smtbmc', '', '[script]'] +
        _script(job, design, model, top, dependence) + ['']))
    # SymbiYosys takes the Yosys command from $YOSYS, which may hold an outer wrapper
    # (e.g. `oseda yosys`); let it use the Yosys next to itself instead.
    env = {k: v for k, v in os.environ.items() if k != 'YOSYS'}
    rc, out = run_cmd(job.sby + ['-f', str(sby_path), '-d', str(wd)], job.workdir,
                      job.timeout, env=env)
    log = wd / 'logfile.txt'
    ev = str(log)
    if rc is None:
        return {'status': TIMEOUT, 'detail': 'sby timed out after {} s'.format(job.timeout),
                'evidence': ev}
    status_file = wd / 'status'
    status = status_file.read_text().split()[0] if status_file.exists() else ERROR
    if status in ('PASS', 'FAIL') and model.independent:
        if not dependence.exists():
            return {'status': ERROR, 'evidence': ev, 'detail': 'no dependence check'}
        cells = [line.split('/', 1)[-1] for line in dependence.read_text().split()]
        if cells:
            return {'status': FAILED, 'evidence': str(dependence),
                    'detail': '{} ({})'.format(DEPENDENT, ', '.join(cells))}
    if status == 'PASS':
        return {'status': PROVEN, 'detail': model.proven, 'evidence': ev}
    if status == 'FAIL':
        traces = sorted(str(p) for p in wd.glob('engine_*/trace*.vcd'))
        detail = model.failed
        failing = failed_assertions(log, model.strip)
        if failing:
            detail += ' (failed: {})'.format(', '.join(failing))
        return {'status': FAILED, 'detail': detail, 'evidence': traces[0] if traces else ev}
    if status in (TIMEOUT, UNKNOWN):
        return {'status': status, 'detail': 'sby status ' + status, 'evidence': ev}
    return {'status': ERROR, 'detail': 'sby status {}: {}'.format(status, out.strip()[-2000:]),
            'evidence': ev}


def failed_assertions(log, strip=''):
    """The names of the assertions that a counterexample in the SymbiYosys log `log`
    violates, without the prefix `strip`: hierarchical names in the model, e.g.
    `i_dut.i_child.i_pf_spec.legal_sel`."""
    text = log.read_text(errors='replace') if log.exists() else ''
    names = sorted(set(_ASSERT_FAILED.findall(text)))
    return [n[len(strip):] if strip and n.startswith(strip) else n for n in names]
