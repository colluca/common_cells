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
import functools
from pathlib import Path

from . import backends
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
    """One parameter configuration to check, or, with a free binding, every value of the
    parameters at once; and how to run the tools on it."""
    scope: dict
    cfg: dict      # the values of a concrete binding; {} for a free one
    workdir: Path
    yosys: list    # command, split into arguments; runs the slang frontend of concrete jobs
    sby: list      # command, split into arguments
    timeout: int   # per tool run, in seconds
    backend: str = backends.DEFAULT
    jasper: list = dataclasses.field(default_factory=lambda: ['jg'])  # command, split
    binding: str = backends.CONCRETE
    sv2lean: list = dataclasses.field(default_factory=lambda: ['sv2lean'])  # command, split
    lake: list = dataclasses.field(default_factory=lambda: ['lake'])  # command, split
    proof_dir: str = None  # of Proofs.lean; None for lean_proofs/ next to the scope file
    action: str = 'prove'  # or 'prepare': the Lean propositions and a proof scaffold, no proof
    # A function that returns the declarations in the sources (`frontend.read_sources`),
    # read once and shared by the jobs of a run; None to read them in the job.
    sources: object = None


def _not_run(why):
    return {'status': MISSING, 'evidence': None, 'detail': 'not run: {}'.format(why)}


def run_job(job):
    """(results, coverage): {obligation: result} of one configuration, and what its proofs
    cover, as the backend gives it (`Backend.prove`); None if no proof ran. The proofs count
    only on a sound setup."""
    job.workdir.mkdir(parents=True, exist_ok=True)
    coverage = None
    kind = job.scope['spec_kind']
    wanted = OBLIGATIONS[kind]
    checked = [ob for ob in CHECK_OBLIGATIONS if ob in wanted]
    free = job.binding == backends.FREE
    try:
        if free:
            # Read from the declarations: a free job is never elaborated at a value.
            bindings = []
            design = frontend.declare(job, bind.free(job))
        else:
            bindings = bind.bindings(job, frontend.submodules(job))
            design = frontend.elaborate(job, bind.write(job, bindings))
    except (frontend.ElaborationError, bind.BindError, slang.FileListError) as e:
        res = {ob: {'status': getattr(e, 'status', ERROR), 'evidence': None,
                    'detail': 'elaboration failed: {}'.format(e)} for ob in checked}
    else:
        res = {}
        if 'interface' in wanted:
            interface_check = frontend.free_interface if free else frontend.interface
            res['interface'] = interface_check(design, kind)
        if 'fragment' in wanted:
            fragment_check = backends.get(job.backend).fragment or frontend.fragment
            res['fragment'] = fragment_check(job, design)
        spec_checks = [ob for ob in SPEC_CHECKS if ob in wanted]
        # The spec is checked, and the proofs run, only if the interface and fragment checks pass.
        unproven = [ob for ob in ('interface', 'fragment')
                    if ob in res and res[ob]['status'] != PROVEN]
        if unproven:
            res.update({ob: _not_run('{} not proven'.format(', '.join(unproven)))
                        for ob in spec_checks})
        else:
            proofs = [ob for ob in PROOF_OBLIGATIONS if ob in wanted]
            if 'composition' in proofs and not frontend.inner_properties(job, design):
                proofs.remove('composition')
                res['composition'] = {'status': PROVEN, 'evidence': None,
                                      'detail': 'nothing to prove: no property inside the DUT'}
            proved, coverage = _prove(job, design, spec_checks, proofs)
            res.update(proved)
    blocking = [ob for ob in checked if res[ob]['status'] != PROVEN]
    if blocking:
        for ob in wanted:
            if ob not in checked:
                res[ob] = _not_run('{} not proven'.format(', '.join(blocking)))
        return res, coverage
    if 'spec.totality' in wanted:
        res['spec.totality'] = totality(res['conformance'])
    if 'composition' in wanted:
        res['composition']['detail'] += '; specs bound: {}'.format(
            ', '.join(map(str, bindings)) or 'none, as no submodule of the DUT has a spec')
    return res, coverage


def _prove(job, design, checks, proofs):
    """({obligation: result}, coverage) of the obligations `checks` and `proofs`, from the
    results of their models on the backend of `job`."""
    res, built = {}, {}
    for ob in checks + proofs:
        try:
            built[ob] = models.build(job, design, models.OBLIGATIONS[ob])
        except models.ModelError as e:
            res[ob] = {'status': ERROR, 'evidence': None, 'detail': 'no model: {}'.format(e)}
    results, coverage = backends.get(job.backend).prove(
        job, design, [built[ob] for ob in checks if ob in built],
        [built[ob] for ob in proofs if ob in built])
    res.update({ob: results.get(m.name, {'status': ERROR, 'evidence': None,
                                         'detail': 'model {} has no result'.format(m.name)})
                for ob, m in built.items()})
    return res, coverage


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


# The configuration ID of the one job of a free binding.
FREE_CONFIG = 'free'


def run_obligations(scope, builddir, jobs, **job_options):
    """Run every configuration, or, for a backend that binds parameters freely, the one job
    that covers every value of them; the free job ignores the values of the scope's parameters.
    Returns (obligations, coverage): one entry per obligation the scope requires, and what the
    free job's proofs cover (`run_job`); None for concrete jobs, whose configurations say it.
    `job_options` are the keyword arguments of each `Job`: how the tools run; `jobs` is how
    many jobs run at once."""
    free = backends.get(job_options.get('backend', backends.DEFAULT)).binding == backends.FREE
    # Cached for this run only: the sources may change between runs.
    sources = functools.cache(lambda: frontend.read_sources(scope['flist']))

    def job(cfg, workdir, binding):
        return Job(scope, cfg, workdir, binding=binding, sources=sources, **job_options)
    if free:
        ids = [FREE_CONFIG]
        todo = [job({}, builddir / FREE_CONFIG, backends.FREE)]
    else:
        configs = list(configurations(scope))
        ids = [config_id(cfg) for cfg in configs]
        todo = [job(cfg, builddir / config_dirname(cfg), backends.CONCRETE) for cfg in configs]
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        results = list(pool.map(run_job, todo))
    obligations = []
    for cid, (res, _) in zip(ids, results):
        for ob in OBLIGATIONS[scope['spec_kind']]:
            entry = {'id': '{}:{}'.format(cid, ob), 'config': cid, 'obligation': ob}
            entry.update(res[ob])
            obligations.append(entry)
    return obligations, (results[0][1] if free else None)
