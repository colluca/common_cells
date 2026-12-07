# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""Shared helpers for the pulp-formal tests.

The tests run Yosys and SymbiYosys on the fixture IP in fixtures/lzc, with the commands
pulp-formal takes by default: $YOSYS and $SBY, or yosys and sby.
"""

import contextlib
import io
import json
import shutil
from pathlib import Path
from unittest import mock

import pytest
import yaml

from pulp_formal import cli, proofs

FIXTURE = Path(__file__).resolve().parent / 'fixtures' / 'lzc'


class FixtureRun:
    """Runs pulp-formal on a copy of the fixture IP in a temporary directory."""

    def __init__(self, tmp_path):
        self.root = tmp_path / 'ip'
        shutil.copytree(str(FIXTURE), str(self.root))
        self.scope = self.root / 'scope.yaml'
        self.flist = self.root / 'sources.f'
        self.builddir = tmp_path / 'build'

    def run(self, *argv):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            rc = cli.main([str(a) for a in argv])
        return rc, out.getvalue()

    def prove(self, widths=None, spec=None):
        argv = ['prove', 'fixture_lzc', '--scope', self.scope, '--flist', self.flist,
                '--builddir', self.builddir]
        if widths:
            argv += ['--only', 'Width=' + widths]
        if spec:
            argv += ['--spec', spec]
        rc, _ = self.run(*argv)
        return rc, self.report()

    def report_path(self):
        return self.builddir / 'fixture_lzc' / 'report.json'

    def report(self):
        path = self.report_path()
        if not path.exists():
            path = self.builddir / 'invalid_scope_report.json'
        return json.loads(path.read_text())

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


def tampered(name, edit):
    """Apply `edit` to the SymbiYosys configuration of the proof `name` (the name of its
    model, e.g. 'conformance'), as a faulty or malicious runner would."""
    real = proofs.render

    def render(model, files):
        text = real(model, files)
        return edit(text) if model.name == name else text

    return mock.patch.object(proofs, 'render', render)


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
