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

from . import backend as backends
from . import bind, frontend, models, slang
from .report import ERROR, MISSING, PROVEN
from .scope import config_dirname, config_id, configurations

# The obligations decided on the design alone, then by the backend: the checks of the spec,
# and the proofs, which run only once every check is proven.
SPEC_CHECKS = ('spec.domain_determinism', 'spec.determinism', 'spec.domain')
CHECK_OBLIGATIONS = ('interface', 'fragment') + SPEC_CHECKS
PROOF_OBLIGATIONS = ('conformance', 'spec.uniqueness', 'composition')

# The obligations of a configuration, by kind of spec. A property spec must also be complete:
# it allows at most one output (uniqueness) and at least one output (totality) per input in
# its domain. An RTL-as-spec DUT is its own spec: it has no interface to match and nothing to
# be proven against, and is only checked to be a valid spec. On the domain of its spec, every
# DUT must satisfy the assertions inside it and, unless it is its own spec, its assumptions
# too (composition).
OBLIGATIONS = {
    'executable': CHECK_OBLIGATIONS + ('conformance', 'composition'),
    'properties': CHECK_OBLIGATIONS + ('spec.uniqueness', 'spec.totality',
                                       'conformance', 'composition'),
    'rtl': ('fragment',) + SPEC_CHECKS + ('composition',),
}


@dataclasses.dataclass
class Job:
    """One parameter configuration to check, and how to run the tools on it."""
    scope: dict
    cfg: dict
    workdir: Path
    yosys: list    # command, split into arguments; runs the slang frontend for every backend
    sby: list      # command, split into arguments
    timeout: int   # per tool run, in seconds
    backend: str = backends.DEFAULT
    jasper: list = dataclasses.field(default_factory=lambda: ['jg'])  # command, split


def _not_run(why):
    return {'status': MISSING, 'evidence': None, 'detail': 'not run: {}'.format(why)}


def run_job(job):
    """All obligations of one configuration. The proofs count only on a sound setup."""
    job.workdir.mkdir(parents=True, exist_ok=True)
    kind = job.scope['spec_kind']
    wanted = OBLIGATIONS[kind]
    checked = [ob for ob in CHECK_OBLIGATIONS if ob in wanted]
    try:
        bindings = bind.bindings(job, frontend.submodules(job))
        design = frontend.elaborate(job, bind.write(job, bindings))
    except (frontend.ElaborationError, bind.BindError, slang.FileListError) as e:
        res = {ob: {'status': getattr(e, 'status', ERROR), 'evidence': None,
                    'detail': 'elaboration failed: {}'.format(e)} for ob in checked}
    else:
        res = {}
        if 'interface' in wanted:
            res['interface'] = frontend.interface(design.dut, design.spec, kind,
                                                  design.evidence)
        if 'fragment' in wanted:
            res['fragment'] = frontend.fragment(job, design)
        spec_checks = [ob for ob in SPEC_CHECKS if ob in wanted]
        # The spec is checked, and the proofs run, only in a supported fragment.
        if 'fragment' in res and res['fragment']['status'] != PROVEN:
            res.update({ob: _not_run('fragment not proven') for ob in spec_checks})
        else:
            sound = all(r['status'] == PROVEN for r in res.values())
            proofs = [ob for ob in PROOF_OBLIGATIONS if ob in wanted and sound]
            if 'composition' in proofs and not frontend.inner_properties(job, design):
                proofs.remove('composition')
                res['composition'] = {'status': PROVEN, 'evidence': None,
                                      'detail': 'nothing to prove: no property inside the DUT'}
            res.update(_prove(job, design, spec_checks, proofs))
    blocking = [ob for ob in checked if res[ob]['status'] != PROVEN]
    if blocking:
        for ob in wanted:
            if ob not in checked:
                res[ob] = _not_run('{} not proven'.format(', '.join(blocking)))
        return res
    if 'spec.totality' in wanted:
        res['spec.totality'] = totality(res['conformance'])
    if 'composition' in wanted:
        res['composition']['detail'] += '; specs bound: {}'.format(
            ', '.join(map(str, bindings)) or 'none, as no submodule of the DUT has a spec')
    return res


def _prove(job, design, checks, proofs):
    """{obligation: result} of the obligations `checks` and `proofs`, from the results of
    their models on the backend of `job`."""
    res, built = {}, {}
    for ob in checks + proofs:
        try:
            built[ob] = models.build(job, design, models.OBLIGATIONS[ob])
        except models.ModelError as e:
            res[ob] = {'status': ERROR, 'evidence': None, 'detail': 'no model: {}'.format(e)}
    results = backends.get(job.backend).prove(
        job, design, [built[ob] for ob in checks if ob in built],
        [built[ob] for ob in proofs if ob in built])
    res.update({ob: results.get(m.name, {'status': ERROR, 'evidence': None,
                                         'detail': 'model {} has no result'.format(m.name)})
                for ob, m in built.items()})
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
                tools['timeout'], tools.get('backend', backends.DEFAULT),
                tools.get('jasper', ['jg']))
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
