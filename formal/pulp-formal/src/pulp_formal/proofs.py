# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""How a proof is run and audited, the same for every proof: SymbiYosys proves the model
built by `harness.py`, and the finished run is audited without trusting its script."""

import os

from . import yosys
from .report import BOUNDED, ERROR, FAILED, PROVEN, TIMEOUT, UNKNOWN
from .util import run_cmd

# Script lines that check the final model: it has exactly one assertion and nothing that
# restricts the inputs.
MODEL_CHECKS = [
    'select -assert-none {}'.format(' '.join('t:\\' + c for c in sorted(yosys.CONSTRAINT_CELLS))),
    'select -assert-count 1 t:$assert',
]


def render(model, files):
    """SymbiYosys configuration of an exhaustive one-step proof of `model`, whose files are
    at the paths `files`. The model checks follow its script."""
    lines = ['[options]', 'mode prove', 'depth 1', '', '[engines]', 'smtbmc', '']
    if files:
        lines += ['[files]'] + [str(f) for f in files] + ['']
    return '\n'.join(lines + ['[script]', 'plugin -i slang.so'] + model.script +
                     MODEL_CHECKS + [''])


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


def run(job, model):
    """Prove `model` in <workdir>/<model name>, and audit the run."""
    files = []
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
    mode, problems = audit_run(wd)
    if status == 'PASS':
        return _passed(mode, problems, ev, model.proven)
    if status == 'FAIL':
        traces = sorted(str(p) for p in wd.glob('engine_*/trace*.vcd'))
        detail = model.failed
        if problems:
            detail += ' (audit problems: {})'.format('; '.join(problems))
        return {'status': FAILED, 'detail': detail, 'evidence': traces[0] if traces else ev}
    if status in (TIMEOUT, UNKNOWN):
        return {'status': status, 'detail': 'sby status ' + status, 'evidence': ev}
    return {'status': ERROR, 'detail': 'sby status {}: {}'.format(status, out.strip()[-2000:]),
            'evidence': ev}


def _passed(mode, problems, ev, proven):
    if mode == 'bmc' and len(problems) == 1:
        return {'status': BOUNDED, 'detail': 'bounded check only', 'evidence': ev}
    if problems:
        return {'status': ERROR, 'detail': 'run rejected by audit: ' + '; '.join(problems),
                'evidence': ev}
    return {'status': PROVEN, 'detail': proven, 'evidence': ev}
