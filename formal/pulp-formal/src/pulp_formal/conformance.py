# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""The conformance obligation: a SymbiYosys proof that the DUT equals the spec, audited
after the run."""

import os

from . import yosys
from .report import BOUNDED, ERROR, FAILED, PROVEN, TIMEOUT, UNKNOWN
from .util import run_cmd


def render_sby(job):
    """SymbiYosys configuration comparing every DUT output with the spec."""
    return '\n'.join([
        '[options]',
        'mode prove',
        'depth 1',
        '',
        '[engines]',
        'smtbmc',
        '',
        '[script]',
        'plugin -i slang.so',
        yosys.read_slang(job.scope['flist'], job.cfg, job.scope['dut']),
        'rename {} pf_dut'.format(job.scope['dut']),
        'design -stash pf_dut_design',
        yosys.read_slang(job.scope['flist'], job.cfg, job.scope['spec']),
        'rename {} pf_spec'.format(job.scope['spec']),
        'design -copy-from pf_dut_design -as pf_dut pf_dut',
        # Undefined DUT bits may take any value; the spec was shown not to depend on its
        # undefined bits by spec.determinism.
        'setundef -undriven -anyseq pf_dut',
        'setundef -undriven -zero pf_spec',
        # Compares every output port; fails if the port lists differ.
        'miter -equiv -flatten -make_assert pf_spec pf_dut pf_miter',
        'hierarchy -top pf_miter',
        'select -assert-none {}'.format(
            ' '.join('t:\\' + c for c in sorted(yosys.CONSTRAINT_CELLS))),
        'select -assert-count 1 t:$assert',
        ''])


def sby_options(config_text):
    """The [options] section of a SymbiYosys configuration."""
    opts, section = {}, None
    for line in config_text.splitlines():
        line = line.strip()
        if line.startswith('[') and line.endswith(']'):
            section = line[1:-1].strip()
        elif section == 'options' and line and not line.startswith('#'):
            key, _, value = line.partition(' ')
            opts[key] = value.strip()
    return opts


def audit_run(wd):
    """Checks of a finished run that do not trust its script. Returns (mode, problems)."""
    cfg = wd / 'config.sby'
    if not cfg.exists():
        return None, ['config.sby missing from the run directory']
    mode = sby_options(cfg.read_text()).get('mode')
    problems = [] if mode == 'prove' else ['mode is {!r}, not prove'.format(mode)]
    prep = wd / 'model' / 'design_prep.il'
    if not prep.exists():
        return mode, problems + ['model/design_prep.il missing']
    found = yosys.rtlil_cells(prep.read_text())
    if found.count('$assert') != 1:
        problems.append('{} assertions in the proved model, expected exactly 1'.format(
            found.count('$assert')))
    if yosys.constraint_cells(found):
        problems.append('proved model contains constraint cells {}'.format(
            yosys.constraint_cells(found)))
    if yosys.state_cells(found):
        problems.append('proved model contains state cells {}'.format(yosys.state_cells(found)))
    return mode, problems


def run_conformance(job):
    wd = job.workdir / 'conformance'
    sby_path = job.workdir / 'conformance.sby'
    sby_path.write_text(render_sby(job))
    # SymbiYosys takes the Yosys command from $YOSYS, which may hold an outer wrapper
    # (e.g. `oseda yosys`); let it use the Yosys next to itself instead.
    env = {k: v for k, v in os.environ.items() if k != 'YOSYS'}
    rc, out = run_cmd(job.sby + ['-f', str(sby_path), '-d', str(wd)], job.workdir,
                      job.timeout, env=env)
    ev = str(wd / 'logfile.txt')
    if rc is None:
        return {'status': TIMEOUT, 'detail': 'sby timed out after {} s'.format(job.timeout),
                'evidence': ev}
    status_file = wd / 'status'
    status = status_file.read_text().split()[0] if status_file.exists() else ERROR
    mode, problems = audit_run(wd)
    if status == 'PASS':
        return _passed(mode, problems, ev)
    if status == 'FAIL':
        traces = sorted(str(p) for p in wd.glob('engine_*/trace*.vcd'))
        detail = 'counterexample found'
        if problems:
            detail += ' (audit problems: {})'.format('; '.join(problems))
        return {'status': FAILED, 'detail': detail, 'evidence': traces[0] if traces else ev}
    if status in (TIMEOUT, UNKNOWN):
        return {'status': status, 'detail': 'sby status ' + status, 'evidence': ev}
    return {'status': ERROR, 'detail': 'sby status {}: {}'.format(status, out.strip()[-2000:]),
            'evidence': ev}


def _passed(mode, problems, ev):
    if mode == 'bmc' and len(problems) == 1:
        return {'status': BOUNDED, 'detail': 'bounded check only', 'evidence': ev}
    if problems:
        return {'status': ERROR, 'detail': 'run rejected by audit: ' + '; '.join(problems),
                'evidence': ev}
    return {'status': PROVEN, 'detail': 'DUT equals spec on all outputs for all inputs',
            'evidence': ev}
