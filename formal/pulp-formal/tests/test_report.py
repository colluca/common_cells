# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""How a report derives its claim."""

import pytest

from pulp_formal.report import (ERROR, FAILED, MISSING, PARTIALLY_VERIFIED, PROVEN,
                                RTL_AS_SPEC_FOR_DECLARED_CONFIGURATIONS, UNVERIFIED,
                                VERIFIED_FOR_DECLARED_CONFIGURATIONS, Report)


def report(scope_status, obligations, kind=None):
    r = Report({})
    if kind:
        r.scope = {'spec_kind': kind}
    r.add([{'id': 'scope', 'status': scope_status}])
    r.add([{'id': c + ':conformance', 'config': c, 'status': s} for c, s in obligations])
    return r


@pytest.mark.parametrize('scope_status, obligations, claim', [
    (PROVEN, [('a', PROVEN), ('b', PROVEN)], VERIFIED_FOR_DECLARED_CONFIGURATIONS),
    (PROVEN, [('a', PROVEN), ('b', MISSING)], PARTIALLY_VERIFIED),
    (PROVEN, [('a', PROVEN), ('b', FAILED)], PARTIALLY_VERIFIED),
    (PROVEN, [('a', FAILED), ('b', MISSING)], UNVERIFIED),
    (ERROR, [('a', MISSING)], UNVERIFIED),
])
def test_claim(scope_status, obligations, claim):
    r = report(scope_status, obligations)
    assert r.claim == claim
    assert bool(r.blockers) == (claim != VERIFIED_FOR_DECLARED_CONFIGURATIONS)


@pytest.mark.parametrize('scope_status, obligations, claim', [
    (PROVEN, [('a', PROVEN), ('b', PROVEN)], RTL_AS_SPEC_FOR_DECLARED_CONFIGURATIONS),
    # Never PARTIALLY_VERIFIED: nothing was verified.
    (PROVEN, [('a', PROVEN), ('b', MISSING)], UNVERIFIED),
    (PROVEN, [('a', PROVEN), ('b', FAILED)], UNVERIFIED),
    (ERROR, [('a', MISSING)], UNVERIFIED),
])
def test_rtl_as_spec_is_never_verified(scope_status, obligations, claim):
    r = report(scope_status, obligations, kind='rtl')
    assert r.claim == claim
    assert bool(r.blockers) == (claim != RTL_AS_SPEC_FOR_DECLARED_CONFIGURATIONS)


def test_proven_configurations():
    r = report(PROVEN, [('a', PROVEN), ('b', FAILED), ('c', PROVEN)])
    assert r.proven_configurations == ['a', 'c']


def test_wall_time_runs_from_the_creation_of_the_report(monkeypatch):
    clock = iter([10.0, 93.25])
    monkeypatch.setattr('pulp_formal.report.time.monotonic', lambda: next(clock))
    assert report(PROVEN, []).to_dict()['wall_time'] == 83.2
