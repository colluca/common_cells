# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""The acceptance gate: which obligations the scope requires, in which order, and which are
derived from others.

The list of obligations is derived from the scope, never from what was run, so a
restricted or failed run reports the missing obligations instead of dropping them.
"""

import concurrent.futures
import dataclasses
from pathlib import Path

from . import checks, harness, proofs
from .report import ERROR, MISSING, PROVEN
from .scope import config_dirname, config_id, configurations

# The obligations of a configuration, by kind of spec. A property spec must also be complete:
# it allows at most one output (uniqueness) and at least one output (totality) per input.
# An RTL-as-spec DUT is its own spec: it has no interface to match and nothing to be proven
# against, and is only checked to be a valid spec.
OBLIGATIONS = {
    'executable': checks.CHECK_OBLIGATIONS + ('conformance',),
    'properties': checks.CHECK_OBLIGATIONS + ('spec.uniqueness', 'spec.totality',
                                              'conformance'),
    'rtl': ('fragment', 'spec.determinism'),
}


@dataclasses.dataclass
class Job:
    """One parameter configuration to check, and how to run the tools on it."""
    scope: dict
    cfg: dict
    workdir: Path
    yosys: list    # command, split into arguments
    sby: list      # command, split into arguments
    timeout: int   # per tool run, in seconds

    @property
    def id(self):
        return config_id(self.cfg)


def run_job(job):
    """All obligations of one configuration. The proofs run only on a sound setup."""
    job.workdir.mkdir(parents=True, exist_ok=True)
    kind = job.scope['spec_kind']
    checked = [ob for ob in checks.CHECK_OBLIGATIONS if ob in OBLIGATIONS[kind]]
    res = checks.run_checks(job, checked)
    blocking = [ob for ob in checked if res[ob]['status'] != PROVEN]
    if blocking:
        for ob in OBLIGATIONS[kind]:
            res.setdefault(ob, {'status': MISSING, 'evidence': None,
                                'detail': 'not run: {} not proven'.format(', '.join(blocking))})
        return res
    if kind == 'executable':
        res['conformance'] = prove(job, harness.executable_conformance)
    elif kind == 'properties':
        ports = checks.dut_ports(job)
        res['conformance'] = prove(job, harness.property_conformance, ports)
        res['spec.uniqueness'] = prove(job, harness.uniqueness, ports)
        res['spec.totality'] = totality(res['conformance'])
    return res


def prove(job, build, *args):
    """Build the model of a proof with `build`, then run and audit the proof."""
    try:
        model = build(job, *args)
    except harness.HarnessError as e:
        return {'status': ERROR, 'evidence': None, 'detail': 'no model: {}'.format(e)}
    return proofs.run(job, model)


def totality(conf):
    """Every input has an output that satisfies the spec. The DUT is the witness: conformance
    shows that its output satisfies the spec on every input. This needs no separate proof for
    a combinational DUT, which has an output for every input."""
    if conf['status'] == PROVEN:
        return {'status': PROVEN, 'evidence': conf['evidence'],
                'detail': 'the DUT is a witness: its output satisfies the spec on every input'}
    return {'status': MISSING, 'evidence': None,
            'detail': 'not established: the DUT is the witness, and conformance is not proven'}


def matches(cfg, only):
    return all(str(cfg[k]) in vals for k, vals in only.items())


def run_obligations(scope, builddir, only, tools, jobs):
    """Run the selected configurations; returns one entry per obligation the scope
    requires."""
    configs = list(configurations(scope))
    todo = [Job(scope, cfg, builddir / config_dirname(cfg), tools['yosys'], tools['sby'],
                tools['timeout'])
            for cfg in configs if matches(cfg, only)]
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        results = dict(zip((j.id for j in todo), pool.map(run_job, todo)))
    obligations = []
    for cfg in configs:
        cid = config_id(cfg)
        res = results.get(cid)
        for ob in OBLIGATIONS[scope['spec_kind']]:
            entry = {'id': '{}:{}'.format(cid, ob), 'config': cid, 'obligation': ob}
            if res is None:
                entry.update(status=MISSING, evidence=None, detail='not run')
            else:
                entry.update(res[ob])
            obligations.append(entry)
    return obligations
