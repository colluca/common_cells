# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""Shared helpers for the pulp-formal tests.

The tests run pulp-formal on the fixture IPs in fixtures/, with the backend of `--backend`
(default: $PULP_FORMAL_BACKEND, or yosys) and the commands pulp-formal takes by default:
$YOSYS and $SBY, or yosys and sby, and $JASPER, or jg. fixtures/lzc has a single IP;
fixtures/pick has an IP and another one that instantiates it, for composite specs; fixtures/counter
has a sequential IP, which only the Jasper backend supports. The fixtures have no Lean proofs,
so with `--backend sv2lean` the tests that run pulp-formal on them are skipped.

Tests marked `yosys_only` check the Yosys backend itself, and are skipped with any other;
tests marked `jasper_only` and `sv2lean_only` likewise.
"""

import contextlib
import io
import json
import os
import shutil
from pathlib import Path

import pytest
import yaml

from pulp_formal import cli

FIXTURES = Path(__file__).resolve().parent / 'fixtures'
BACKENDS = ('yosys', 'jasper', 'sv2lean')


def pytest_addoption(parser):
    parser.addoption('--backend', choices=BACKENDS,
                     default=os.environ.get('PULP_FORMAL_BACKEND', 'yosys'),
                     help='backend that the end-to-end tests run pulp-formal with')


def pytest_configure(config):
    config.addinivalue_line('markers', 'yosys_only: checks the Yosys backend itself')
    config.addinivalue_line('markers', 'jasper_only: checks the Jasper backend itself')
    config.addinivalue_line('markers', 'sv2lean_only: checks the sv2lean backend itself')


def pytest_collection_modifyitems(config, items):
    backend = config.getoption('--backend')
    for item in items:
        for name in BACKENDS:
            if name != backend and item.get_closest_marker(name + '_only'):
                item.add_marker(pytest.mark.skip(reason='{} backend only'.format(name)))


@pytest.fixture
def backend(request):
    name = request.config.getoption('--backend')
    if name == 'sv2lean':
        pytest.skip('the fixtures have no Lean proofs')
    return name


class FixtureRun:
    """Runs pulp-formal on a copy of the fixture `name` in a temporary directory, with
    `dut` as the DUT by default, with the backend `backend`."""

    def __init__(self, tmp_path, name='lzc', dut='fixture_lzc', backend='yosys'):
        self.root = tmp_path / 'ip'
        shutil.copytree(str(FIXTURES / name), str(self.root))
        self.scope = self.root / 'scope.yaml'
        self.flist = self.root / 'sources.f'
        self.builddir = tmp_path / 'build'
        self.dut = dut
        self.backend = backend

    def run(self, *argv):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            rc = cli.main([str(a) for a in argv])
        return rc, out.getvalue()

    def prove(self, widths=None, spec=None, dut=None):
        """Run `prove`; `widths`, as in '2,3', restricts the Width parameter of the scope to
        these values."""
        if dut:
            self.dut = dut
        if widths:
            self.edit_scope(lambda s: s['parameters'].update(
                Width=[int(w) for w in widths.split(',')]))
        argv = ['prove', self.dut, '--scope', self.scope, '--flist', self.flist,
                '--builddir', self.builddir, '--backend', self.backend]
        if spec:
            argv += ['--spec', spec]
        rc, _ = self.run(*argv)
        return rc, self.report()

    def report_path(self):
        return self.builddir / self.dut / 'report.json'

    def report(self):
        return json.loads(self.report_path().read_text())

    def mutate(self, rel, old, new):
        """Make a fixture file faulty, in this run's copy of the fixture."""
        path = self.root / rel
        text = path.read_text()
        assert text.count(old) == 1, 'mutation anchor not found in ' + rel
        path.write_text(text.replace(old, new))

    def edit_scope(self, edit):
        scope = yaml.safe_load(self.scope.read_text())
        edit(scope)
        self.scope.write_text(yaml.safe_dump(scope))


@pytest.fixture
def fx(tmp_path, backend):
    return FixtureRun(tmp_path, backend=backend)


@pytest.fixture
def pick(tmp_path, backend):
    return FixtureRun(tmp_path, 'pick', 'fixture_pick_pair', backend)


def status(report, obligation, width, leading):
    oid = 'Leading={},Width={}:{}'.format(leading, width, obligation)
    matches = [o for o in report['obligations'] if o['id'] == oid]
    assert len(matches) == 1, oid
    return matches[0]['status']


def statuses(report, obligation, widths):
    """{(width, leading): status} for both values of Leading."""
    return {(w, l): status(report, obligation, w, l) for w in widths for l in (0, 1)}


def all_equal(report, obligation, widths, expected):
    return statuses(report, obligation, widths) == {
        (w, l): expected for w in widths for l in (0, 1)}
