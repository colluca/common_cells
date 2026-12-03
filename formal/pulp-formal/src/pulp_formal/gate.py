# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""The acceptance gate: runs every obligation the scope requires.

The list of obligations is derived from the scope, never from what was run, so a
restricted or failed run reports the missing obligations instead of dropping them.
"""

import concurrent.futures
import dataclasses
from pathlib import Path

from . import checks, conformance
from .report import MISSING, PROVEN
from .scope import config_dirname, config_id, configurations

CONFIG_OBLIGATIONS = checks.CHECK_OBLIGATIONS + ('conformance',)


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
    """All obligations of one configuration. Conformance runs only on a sound setup."""
    job.workdir.mkdir(parents=True, exist_ok=True)
    res = checks.run_checks(job)
    blocking = [ob for ob in checks.CHECK_OBLIGATIONS if res[ob]['status'] != PROVEN]
    if blocking:
        res['conformance'] = {'status': MISSING, 'evidence': None,
                              'detail': 'not run: {} not proven'.format(', '.join(blocking))}
    else:
        res['conformance'] = conformance.run_conformance(job)
    return res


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
        for ob in CONFIG_OBLIGATIONS:
            entry = {'id': '{}:{}'.format(cid, ob), 'config': cid, 'obligation': ob}
            if res is None:
                entry.update(status=MISSING, evidence=None, detail='not run')
            else:
                entry.update(res[ob])
            obligations.append(entry)
    return obligations

