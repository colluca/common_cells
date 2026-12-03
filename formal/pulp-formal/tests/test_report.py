# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""How a report derives its claim."""

import pytest

from pulp_formal.report import (ERROR, FAILED, MISSING, PARTIAL, PROVEN, UNVERIFIED, VERIFIED,
                                Report)


def report(scope_status, obligations, filters=None):
    r = Report(filters or {}, {})
    r.add([{'id': 'scope', 'status': scope_status}])
    r.add([{'id': c + ':conformance', 'config': c, 'status': s} for c, s in obligations])
    return r


@pytest.mark.parametrize('scope_status, obligations, filters, claim', [
    (PROVEN, [('a', PROVEN), ('b', PROVEN)], None, VERIFIED),
    (PROVEN, [('a', PROVEN), ('b', MISSING)], {'W': {'1'}}, PARTIAL),
    (PROVEN, [('a', PROVEN), ('b', FAILED)], None, PARTIAL),
    (PROVEN, [('a', FAILED), ('b', MISSING)], None, UNVERIFIED),
    (ERROR, [('a', MISSING)], None, UNVERIFIED),
])
def test_claim(scope_status, obligations, filters, claim):
    r = report(scope_status, obligations, filters)
    assert r.claim == claim
    assert bool(r.blockers) == (claim != VERIFIED)


def test_proven_configurations():
    r = report(PROVEN, [('a', PROVEN), ('b', FAILED), ('c', PROVEN)])
    assert r.proven_configurations == ['a', 'c']
