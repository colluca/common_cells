# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""Command-line behaviour on invalid input, where no job is started."""

from pulp_formal.report import ERROR, UNVERIFIED


def test_invalid_scope_fails_closed(fx):
    fx.edit_scope(lambda s: s['parameters'].update(Width={'range': [4, 2]}))
    rc, report = fx.prove()
    assert rc != 0
    assert report['claim'] == UNVERIFIED
    assert report['obligations'] == [
        {'id': 'scope', 'status': ERROR,
         'detail': 'scope.parameters.Width: empty range [4, 2]'}]


def test_unsupported_feature_runs_nothing(fx):
    fx.edit_scope(lambda s: s.update(fragment='sequential'))
    rc, report = fx.prove()
    assert rc != 0
    assert report['claim'] == UNVERIFIED
    [scope] = report['obligations']
    assert scope['status'] == ERROR and scope['detail'].startswith('data.fragment ')
    assert report['ip'] == 'fixture_lzc'
    assert [p.name for p in (fx.builddir / 'fixture_lzc').iterdir()] == ['report.json']

