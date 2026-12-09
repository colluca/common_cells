# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""Shared helpers for the pulp-formal tests.

The tests run Yosys and SymbiYosys on the fixture IPs in fixtures/, with the commands
pulp-formal takes by default: $YOSYS and $SBY, or yosys and sby. fixtures/lzc has a single
IP; fixtures/pick has an IP and another one that instantiates it, for composition.
"""

import contextlib
import io
import json
import shutil
from pathlib import Path

import pytest
import yaml

from pulp_formal import cli

FIXTURES = Path(__file__).resolve().parent / 'fixtures'


class FixtureRun:
    """Runs pulp-formal on a copy of the fixture `name` in a temporary directory, with
    `dut` as the DUT by default."""

    def __init__(self, tmp_path, name='lzc', dut='fixture_lzc'):
        self.root = tmp_path / 'ip'
        shutil.copytree(str(FIXTURES / name), str(self.root))
        self.scope = self.root / 'scope.yaml'
        self.flist = self.root / 'sources.f'
        self.builddir = tmp_path / 'build'
        self.dut = dut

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
                '--builddir', self.builddir]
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
def fx(tmp_path):
    return FixtureRun(tmp_path)


@pytest.fixture
def pick(tmp_path):
    return FixtureRun(tmp_path, 'pick', 'fixture_pick_pair')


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
