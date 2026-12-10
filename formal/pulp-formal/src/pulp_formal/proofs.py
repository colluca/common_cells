# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""How a proof is run, the same for every proof: SymbiYosys proves the model built by
`harness.py`, and its result is mapped to a status."""

import os
import re

from .report import ERROR, FAILED, PROVEN, TIMEOUT, UNKNOWN
from .util import run_cmd

# How SymbiYosys logs an assertion that a counterexample violates.
_ASSERT_FAILED = re.compile(r'Assert failed in [^:\s]+: (\S+)')


def render(model, files):
    """SymbiYosys configuration of an exhaustive one-step proof of `model`, whose files are
    at the paths `files`."""
    lines = ['[options]', 'mode prove', 'depth 1', '', '[engines]', 'smtbmc', '']
    if files:
        lines += ['[files]'] + [str(f) for f in files] + ['']
    return '\n'.join(lines + ['[script]'] + model.script + [''])


def run(job, model):
    """Prove `model` in <workdir>/<model name>."""
    files = list(model.netlists)
    for name, text in model.files:
        path = job.workdir / name
        path.write_text(text)
        files.append(path)
    wd = job.workdir / model.name
    sby_path = job.workdir / (model.name + '.sby')
    sby_path.write_text(render(model, files))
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
    if status == 'PASS':
        return {'status': PROVEN, 'detail': model.proven, 'evidence': ev}
    if status == 'FAIL':
        traces = sorted(str(p) for p in wd.glob('engine_*/trace*.vcd'))
        detail = model.failed
        failing = failed_assertions(wd / 'logfile.txt')
        if failing:
            detail += ' (failed: {})'.format(', '.join(failing))
        return {'status': FAILED, 'detail': detail, 'evidence': traces[0] if traces else ev}
    if status in (TIMEOUT, UNKNOWN):
        return {'status': status, 'detail': 'sby status ' + status, 'evidence': ev}
    return {'status': ERROR, 'detail': 'sby status {}: {}'.format(status, out.strip()[-2000:]),
            'evidence': ev}


def failed_assertions(log):
    """The names of the assertions that a counterexample in the SymbiYosys log `log`
    violates: hierarchical names in the model, e.g. `i_dut.i_child.i_pf_spec.legal_sel`."""
    text = log.read_text(errors='replace') if log.exists() else ''
    return sorted(set(_ASSERT_FAILED.findall(text)))
