# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""The status of every IP, from handcrafted reports: no tool is run."""

import contextlib
import io
import json

import pytest

from pulp_formal import cli
from pulp_formal.gate import OBLIGATIONS
from pulp_formal.report import (ERROR, FAILED, MISSING, PARTIAL, PROVEN, RTL_AS_SPEC,
                                UNSUPPORTED, UNVERIFIED, VERIFIED)
from pulp_formal.status import COLUMNS, cell


def obligations(kind, configs, status=None):
    """The obligations of a report of `kind` over the configurations `configs`, all
    PROVEN except those that `status(config, obligation)` gives another status."""
    return [{'id': '{}:{}'.format(c, ob), 'config': c, 'obligation': ob,
             'status': (status and status(c, ob)) or PROVEN}
            for c in configs for ob in OBLIGATIONS[kind]]


def report(claim, kind=None, obs=(), proven=(), declared=0):
    r = {'claim': claim, 'obligations': [{'id': 'scope', 'status': PROVEN}] + list(obs)}
    if kind:
        r['spec'] = {'module': 'x', 'kind': kind}
        r['domain'] = {'parameters': {}, 'declared_configurations': declared,
                       'proven_configurations': list(proven)}
    else:
        r['obligations'][0]['status'] = ERROR
    return r


@pytest.fixture
def tree(tmp_path):
    """A package with the sources `ip_<x>.sv`, a package and an interface, a manifest of
    the given DUTs, and the given reports."""
    def make(sources, duts, reports):
        src = tmp_path / 'src'
        src.mkdir()
        for name in sources:
            (src / name).write_text('')
        flist = tmp_path / 'ips.f'
        flist.write_text('+incdir+include\n' + ''.join('src/{}\n'.format(n) for n in sources))
        manifest = tmp_path / 'manifest.yaml'
        manifest.write_text('ips:\n' + ''.join(
            '  - {{dut: {}, scope: {}/scope.yaml}}\n'.format(d, d) for d in duts))
        for dut, r in reports.items():
            (tmp_path / 'build' / dut).mkdir(parents=True)
            text = r if isinstance(r, str) else json.dumps(r)
            (tmp_path / 'build' / dut / 'report.json').write_text(text)
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            rc = cli.main(['status', '--manifest', str(manifest), '--flist', str(flist),
                           '--builddir', str(tmp_path / 'build')])
        assert rc == 0
        lines = out.getvalue().splitlines()
        assert lines[2] == ''
        return lines[:2], table(lines[3], lines[4:])
    return make


def table(header, lines):
    """The rows of a rendered table, by IP: {column: cell}. The cells of a column start
    where its name does in the header."""
    names = header.split()
    starts = [header.index(' ' + n + ' ') + 1 if i else 0 for i, n in enumerate(names[:-1])]
    starts.append(header.rindex(' ' + names[-1]) + 1)
    bounds = list(zip(starts, starts[1:] + [None]))
    rows = [{n: line[a:b].strip() for n, (a, b) in zip(names, bounds)} for line in lines]
    return {r['IP']: r for r in rows}


def cells(row):
    """The cells of the obligations of a row."""
    return {ob: row[ob] for ob in COLUMNS}


def test_every_state(tree):
    configs = ['W=1', 'W=2']
    reports = {
        'ip_exe': report(VERIFIED, 'executable', obligations('executable', configs),
                         configs, 2),
        'ip_rtl': report(RTL_AS_SPEC, 'rtl', obligations('rtl', configs), configs, 2),
        'ip_bad': report(UNVERIFIED),
        'ip_failing': report(PARTIAL, 'properties', obligations(
            'properties', configs,
            lambda c, ob: FAILED if (c, ob) == ('W=2', 'conformance') else None),
            ['W=1'], 2),
    }
    summary, rows = tree(
        ['ip_exe.sv', 'ip_rtl.sv', 'ip_bad.sv', 'ip_failing.sv', 'ip_none.sv', 'ip_todo.sv',
         'ip_pkg.sv', 'ip_intf.sv'],
        ['ip_exe', 'ip_rtl', 'ip_bad', 'ip_failing', 'ip_todo'], reports)
    assert summary == [
        '5 of 6 IPs have a spec: 1 verified, 1 rtl as spec, 1 partial, 1 unverified, '
        '1 no report, 1 no spec',
        'configurations proven: 5 of 6 declared']
    # Packages and interfaces are not IPs.
    # By kind of spec, then by IP; those of unknown kind next, and those without a spec last.
    assert list(rows) == ['ip_exe', 'ip_failing', 'ip_rtl', 'ip_bad', 'ip_todo', 'ip_none']
    assert (rows['ip_none']['state'], rows['ip_none']['spec']) == ('no spec', '-')
    assert rows['ip_todo']['state'] == 'no report'
    assert (rows['ip_bad']['state'], rows['ip_bad']['spec']) == ('unverified', '-')
    assert set(cells(rows['ip_bad']).values()) == {'-'}

    exe = cells(rows['ip_exe'])
    assert (rows['ip_exe']['state'], rows['ip_exe']['spec']) == ('verified', 'executable')
    assert {ob: c for ob, c in exe.items() if c != '-'} == dict.fromkeys(
        OBLIGATIONS['executable'], 'PROVEN 2/2')
    # Obligations that the kind does not have.
    assert exe['spec.uniqueness'] == exe['spec.totality'] == '-'
    assert cells(rows['ip_rtl'])['interface'] == '-'
    assert cells(rows['ip_failing'])['conformance'] == 'FAILED 1/2'
    assert cells(rows['ip_failing'])['spec.totality'] == 'PROVEN 2/2'


def test_a_dut_of_the_manifest_is_listed_also_if_not_in_the_sources(tree):
    _, rows = tree(['ip_a.sv'], ['ip_elsewhere'], {})
    assert sorted(rows) == ['ip_a', 'ip_elsewhere']
    assert rows['ip_a']['state'] == 'no spec'
    assert rows['ip_elsewhere']['state'] == 'no report'


def test_an_unreadable_report_is_no_report(tree):
    _, rows = tree(['ip_a.sv'], ['ip_a'], {'ip_a': '{'})
    assert rows['ip_a']['state'] == 'no report'


def test_invalid_manifest(tmp_path):
    (tmp_path / 'ips.f').write_text('')
    with pytest.raises(SystemExit, match='pulp-formal status: .*manifest.yaml'):
        cli.main(['status', '--manifest', str(tmp_path / 'manifest.yaml'),
                  '--flist', str(tmp_path / 'ips.f')])


@pytest.mark.parametrize('statuses, expected', [
    ([PROVEN, PROVEN], 'PROVEN 2/2'),
    ([PROVEN, MISSING, FAILED, MISSING], 'FAILED 1/4'),
    ([UNSUPPORTED, MISSING, UNSUPPORTED], 'UNSUPPORTED 2/3'),
    (['SOMETHING_NEW', FAILED], 'SOMETHING_NEW 1/2'),
    ([], MISSING),
])
def test_cell_shows_the_worst_status(statuses, expected):
    assert cell([{'status': s} for s in statuses]) == expected


def test_columns_hold_every_obligation():
    assert all(set(obs) <= set(COLUMNS) for obs in OBLIGATIONS.values())
