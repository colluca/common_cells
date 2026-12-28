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
from pulp_formal.report import (ERROR, FAILED, MISSING, PARTIALLY_VERIFIED, PROVEN,
                                RTL_AS_SPEC_FOR_DECLARED_CONFIGURATIONS, UNSUPPORTED, UNVERIFIED,
                                VERIFIED, VERIFIED_FOR_DECLARED_CONFIGURATIONS)
from pulp_formal.status import COLUMNS, cell, code_lines, metrics, row


def obligations(kind, configs, status=None):
    """The obligations of a report of `kind` over the configurations `configs`, all
    PROVEN except those that `status(config, obligation)` gives another status."""
    return [{'id': '{}:{}'.format(c, ob), 'config': c, 'obligation': ob,
             'status': (status and status(c, ob)) or PROVEN}
            for c in configs for ob in OBLIGATIONS[kind]]


def report(claim, kind=None, obs=(), proven=(), declared=0, module='x'):
    r = {'claim': claim, 'obligations': [{'id': 'scope', 'status': PROVEN}] + list(obs)}
    if kind:
        r['spec'] = {'module': module, 'kind': kind}
        r['domain'] = {'parameters': {}, 'declared_configurations': declared,
                       'proven_configurations': list(proven)}
    else:
        r['obligations'][0]['status'] = ERROR
    return r


@pytest.fixture
def tree(tmp_path):
    """A package with the given sources, a manifest of the given DUTs, with their scopes in
    `<dut>/`, the given reports, and the `files` given by path relative to the package. The
    scope of a DUT has the kind of spec `kinds` gives, or else that of its report; with
    neither, it has no scope file."""
    def make(sources, duts, reports, extra=(), files=None, kinds=None):
        src = tmp_path / 'src'
        src.mkdir()
        for name in sources:
            (src / name).write_text('')
        for dut in duts:
            r = reports.get(dut)
            kind = (kinds or {}).get(dut) or (
                r['spec']['kind'] if isinstance(r, dict) and 'spec' in r else None)
            if kind:
                (tmp_path / dut).mkdir()
                (tmp_path / dut / 'scope.yaml').write_text('spec_kind: {}\n'.format(kind))
        for rel, text in (files or {}).items():
            (tmp_path / rel).parent.mkdir(parents=True, exist_ok=True)
            (tmp_path / rel).write_text(text)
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
                           '--builddir', str(tmp_path / 'build')] + list(extra))
        assert rc == 0
        lines = out.getvalue().splitlines()
        blank = lines.index('')
        return lines[:blank], table(lines[blank + 1], lines[blank + 2:])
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



def test_a_report_of_the_sv2lean_backend(tree):
    """A report with free parameters is verified for all of them, and adds no configuration
    to those proven."""
    configs = ['W=1', 'W=2']
    free = report(VERIFIED, 'executable', obligations('executable', ['free']))
    free['domain'] = {'binding': 'free', 'scope_grid_unused': {}}
    summary, rows = tree(
        ['ip_free.sv', 'ip_exe.sv'], ['ip_free', 'ip_exe'],
        {'ip_free': free,
         'ip_exe': report(VERIFIED_FOR_DECLARED_CONFIGURATIONS, 'executable',
                          obligations('executable', configs), configs, 2)})
    assert summary == [
        '2 of 2 IPs have a spec: 1 verified, 1 verified for declared configurations',
        'configurations proven: 2 of 2 declared']
    assert rows['ip_free']['state'] == 'verified'
    # One job covers every value of the parameters.
    assert set(cells(rows['ip_free']).values()) - {'-'} == {'PROVEN 1/1'}
    assert metrics([['ip_free', rows['ip_free']['state'], 'executable'],
                    ['ip_exe', rows['ip_exe']['state'], 'executable']], {})['verified'] == 2

def test_every_state(tree):
    configs = ['W=1', 'W=2']
    reports = {
        'ip_exe': report(VERIFIED_FOR_DECLARED_CONFIGURATIONS, 'executable',
                         obligations('executable', configs), configs, 2),
        'ip_rtl': report(RTL_AS_SPEC_FOR_DECLARED_CONFIGURATIONS, 'rtl',
                         obligations('rtl', configs), configs, 2),
        'ip_bad': report(UNVERIFIED),
        'ip_failing': report(PARTIALLY_VERIFIED, 'predicate', obligations(
            'predicate', configs,
            lambda c, ob: FAILED if (c, ob) == ('W=2', 'conformance') else None),
            ['W=1'], 2),
    }
    reports['ip_exe']['wall_time'] = 83.25
    summary, rows = tree(
        ['ip_exe.sv', 'ip_rtl.sv', 'ip_bad.sv', 'ip_failing.sv', 'ip_none.sv', 'ip_todo.sv',
         'ip_pkg.sv', 'ip_intf.sv'],
        ['ip_exe', 'ip_rtl', 'ip_bad', 'ip_failing', 'ip_todo', 'ip_lost'], reports,
        kinds={'ip_todo': 'rtl'})
    assert summary == [
        '6 of 7 IPs have a spec: 1 verified for declared configurations, '
        '1 rtl as spec for declared configurations, 1 partial, 1 unverified, '
        '2 no report, 1 no spec',
        'configurations proven: 5 of 6 declared']
    # Packages and interfaces are not IPs.
    # By kind of spec, then by IP; those of unknown kind next, and those without a spec last.
    assert list(rows) == ['ip_exe', 'ip_failing', 'ip_rtl', 'ip_todo', 'ip_bad', 'ip_lost',
                          'ip_none']
    assert (rows['ip_none']['state'], rows['ip_none']['spec']) == ('no spec', '-')
    # The kind of spec is that of the scope, also without a report.
    assert (rows['ip_todo']['state'], rows['ip_todo']['spec']) == ('no report', 'rtl')
    assert set(cells(rows['ip_todo']).values()) == {'-'}
    # Without a scope that can be read, the kind is unknown.
    assert (rows['ip_lost']['state'], rows['ip_lost']['spec']) == ('no report', '-')
    assert (rows['ip_bad']['state'], rows['ip_bad']['spec']) == ('unverified', '-')
    assert set(cells(rows['ip_bad']).values()) == {'-'}

    exe = cells(rows['ip_exe'])
    assert (rows['ip_exe']['state'], rows['ip_exe']['spec']) == (
        'verified for declared configurations', 'executable')
    assert {ob: c for ob, c in exe.items() if c != '-'} == dict.fromkeys(
        OBLIGATIONS['executable'], 'PROVEN 2/2')
    # Obligations that the kind does not have.
    assert exe['spec.uniqueness'] == exe['spec.totality'] == '-'
    assert cells(rows['ip_rtl'])['interface'] == '-'
    assert cells(rows['ip_failing'])['conformance'] == 'FAILED 1/2'
    assert cells(rows['ip_failing'])['spec.totality'] == 'PROVEN 2/2'
    # The wall time of the run, if its report has one.
    assert rows['ip_exe']['time'] == '83.2s'
    assert rows['ip_rtl']['time'] == rows['ip_todo']['time'] == rows['ip_none']['time'] == '-'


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


def test_metrics():
    configs = ['W=1']
    rows = [
        row('ip_none', False, None, None),
        row('ip_todo', True, 'rtl', None),
        row('ip_lost', True, None, None),
        row('ip_bad', True, None, report(UNVERIFIED)),
        row('ip_exe', True, 'executable', report(
            VERIFIED_FOR_DECLARED_CONFIGURATIONS, 'executable', obligations('executable', configs),
            configs, 1)),
        row('ip_rtl', True, 'rtl', report(
            RTL_AS_SPEC_FOR_DECLARED_CONFIGURATIONS, 'rtl', obligations('rtl', configs),
            configs, 1)),
        row('ip_predicate', True, 'predicate', report(PARTIALLY_VERIFIED, 'predicate', [], [], 1)),
    ]
    # An RTL-as-spec IP is not verified; the kinds follow gate order, then the unknown ones.
    assert metrics(rows, {'ip_exe': (1, 2)}) == {'ips': 7, 'verified': 1, 'kinds': {
        'executable': 1, 'predicate': 1, 'rtl': 2, 'unknown': 2}, 'sizes': {'ip_exe': (1, 2)}}


def test_plot(tree, tmp_path):
    pytest.importorskip('matplotlib')
    png = tmp_path / 'status.png'
    reports = {'ip_a': report(VERIFIED_FOR_DECLARED_CONFIGURATIONS, 'executable',
                              obligations('executable', ['W=1']), ['W=1'], 1,
                              module='ip_a_spec')}
    # With the sizes of a spec, which add a chart.
    _, rows = tree(['ip_a.sv', 'ip_b.sv'], ['ip_a'], reports, extra=['--plot', str(png)],
                   files={'src/ip_a.sv': 'module ip_a;\nendmodule\n',
                          'ip_a/ip_a_spec.sv': 'module ip_a_spec;\nendmodule\n'})
    assert sorted(rows) == ['ip_a', 'ip_b']
    assert png.read_bytes().startswith(b'\x89PNG')


def test_code_lines(tmp_path):
    path = tmp_path / 'a.sv'
    path.write_text('// header\n\nmodule a; /* one\n two */\n  assign x = y; // why\n'
                    '  /* alone */\nendmodule\n')
    assert code_lines(path) == 3


def test_spec_size(tree):
    configs = ['W=1']
    reports = {
        'ip_exe': report(VERIFIED_FOR_DECLARED_CONFIGURATIONS, 'executable',
                         obligations('executable', configs), configs, 1, module='ip_exe_spec'),
        'ip_rtl': report(RTL_AS_SPEC_FOR_DECLARED_CONFIGURATIONS, 'rtl',
                         obligations('rtl', configs), configs, 1, module='ip_rtl'),
        # Its spec file is missing, so it is not counted.
        'ip_lost': report(VERIFIED_FOR_DECLARED_CONFIGURATIONS, 'executable',
                          obligations('executable', configs), configs, 1,
                          module='ip_lost_spec'),
    }
    summary, _ = tree(['ip_exe.sv', 'ip_rtl.sv', 'ip_lost.sv'], list(reports), reports,
                      files={'src/ip_exe.sv': 'module ip_exe;\n// c\nassign a = b;\n'
                                              'assign c = d;\nendmodule\n',
                             'ip_exe/ip_exe_spec.sv': 'module ip_exe_spec;\nendmodule\n'})
    assert summary[2] == ('spec size: 2 lines for 4 lines of RTL (0.50x), over 1 IPs with a '
                          'separate spec')
