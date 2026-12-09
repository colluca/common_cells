# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""The acceptance gate: which obligations the scope requires, in which order, and which are
derived from others.

The list of obligations is derived from the scope, never from what was run, so a
failed run reports the missing obligations instead of dropping them.
"""

import concurrent.futures
import dataclasses
from pathlib import Path

from . import bind, checks, elaboration, harness, proofs
from .report import ERROR, MISSING, PROVEN
from .scope import config_dirname, config_id, configurations

# The obligations of a configuration, by kind of spec. A property spec must also be complete:
# it allows at most one output (uniqueness) and at least one output (totality) per input in
# its domain. An RTL-as-spec DUT is its own spec: it has no interface to match and nothing to
# be proven against, and is only checked to be a valid spec. Every DUT must respect the
# domains of the instances inside it (composition).
OBLIGATIONS = {
    'executable': checks.CHECK_OBLIGATIONS + ('conformance', 'composition'),
    'properties': checks.CHECK_OBLIGATIONS + ('spec.uniqueness', 'spec.totality',
                                              'conformance', 'composition'),
    'rtl': ('fragment', 'spec.determinism', 'spec.domain', 'composition'),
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


def run_job(job):
    """All obligations of one configuration. The proofs run only on a sound setup."""
    job.workdir.mkdir(parents=True, exist_ok=True)
    kind = job.scope['spec_kind']
    checked = [ob for ob in checks.CHECK_OBLIGATIONS if ob in OBLIGATIONS[kind]]
    try:
        bindings = bind.bindings(job, elaboration.submodules(job))
        design = elaboration.netlists(job, [bind.write(job, bindings)])
    except (elaboration.ElaborationError, bind.BindError) as e:
        res = {ob: {'status': getattr(e, 'status', ERROR), 'evidence': None,
                    'detail': 'elaboration failed: {}'.format(e)} for ob in checked}
    else:
        res = checks.run_checks(job, design, checked)
    blocking = [ob for ob in checked if res[ob]['status'] != PROVEN]
    if blocking:
        for ob in OBLIGATIONS[kind]:
            res.setdefault(ob, {'status': MISSING, 'evidence': None,
                                'detail': 'not run: {} not proven'.format(', '.join(blocking))})
        return res
    if kind == 'executable':
        res['conformance'] = prove(job, harness.executable_conformance, design)
    elif kind == 'properties':
        res['conformance'] = prove(job, harness.property_conformance, design)
        res['spec.uniqueness'] = prove(job, harness.uniqueness, design)
        res['spec.totality'] = totality(res['conformance'])
    res['composition'] = composition(job, design, bindings)
    return res


def prove(job, build, *args):
    """Build the model of a proof with `build(job, *args)`, then run the proof."""
    try:
        model = build(job, *args)
    except harness.HarnessError as e:
        return {'status': ERROR, 'evidence': None, 'detail': 'no model: {}'.format(e)}
    return proofs.run(job, model)


def composition(job, design, bindings):
    """The properties inside the DUT hold on its domain. Without any, there is nothing to
    prove."""
    specs = '; specs bound: {}'.format(
        ', '.join(map(str, bindings)) or 'none, as no submodule of the DUT has a spec')
    if not harness.inner_properties(job, design):
        return {'status': PROVEN, 'evidence': None,
                'detail': 'nothing to prove: no property inside the DUT' + specs}
    res = prove(job, harness.composition, design)
    res['detail'] += specs
    return res


def totality(conf):
    """Every input in the domain has an output that satisfies the spec. The DUT is the
    witness: conformance shows that its output satisfies the spec on every input in the
    domain. This needs no separate proof for a combinational DUT, which has an output for
    every input."""
    if conf['status'] == PROVEN:
        return {'status': PROVEN, 'evidence': conf['evidence'],
                'detail': 'the DUT is a witness: its output satisfies the spec on every input '
                          'in the domain'}
    return {'status': MISSING, 'evidence': None,
            'detail': 'not established: the DUT is the witness, and conformance is not proven'}


def run_obligations(scope, builddir, tools, jobs):
    """Run every configuration; returns one entry per obligation the scope requires."""
    configs = list(configurations(scope))
    todo = [Job(scope, cfg, builddir / config_dirname(cfg), tools['yosys'], tools['sby'],
                tools['timeout'])
            for cfg in configs]
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        results = list(pool.map(run_job, todo))
    obligations = []
    for cfg, res in zip(configs, results):
        cid = config_id(cfg)
        for ob in OBLIGATIONS[scope['spec_kind']]:
            entry = {'id': '{}:{}'.format(cid, ob), 'config': cid, 'obligation': ob}
            entry.update(res[ob])
            obligations.append(entry)
    return obligations
