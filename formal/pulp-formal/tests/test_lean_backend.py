# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""End-to-end tests of the `sv2lean` backend on `cc_binary_to_gray`, with its free parameter.

They run `pulp-formal prepare` and `prove --backend sv2lean` on a copy of the IP's RTL, canonical
spec, scope and checked-in proofs. They are `sv2lean_only`: they need sv2lean (installed next to
pulp-formal), Lake and sv2lean's built Lean package."""

import shutil
import sys
from pathlib import Path

import pytest

from pulp_formal.report import UNVERIFIED, VERIFIED

from conftest import FixtureRun
from test_lean_admission import lake

REPO = Path(__file__).resolve().parents[3]
SV2LEAN = shutil.which('sv2lean') or str(Path(sys.executable).parent / 'sv2lean')

OBLIGATIONS = ('interface', 'fragment', 'spec.domain_determinism', 'spec.determinism',
               'spec.domain', 'conformance')


class Run(FixtureRun):
    """pulp-formal on a copy of cc_binary_to_gray."""

    def __init__(self, tmp_path):
        self.root = tmp_path / 'ip'
        (self.root / 'lean_proofs').mkdir(parents=True)
        shutil.copy(str(REPO / 'src' / 'cc_binary_to_gray.sv'), str(self.root))
        spec_dir = REPO / 'formal' / 'specs' / 'cc_binary_to_gray'
        for name in ('cc_binary_to_gray_spec.sv', 'scope.yaml'):
            shutil.copy(str(spec_dir / name), str(self.root))
        shutil.copy(str(spec_dir / 'lean_proofs' / 'Proofs.lean'), str(self.root / 'lean_proofs'))
        self.scope = self.root / 'scope.yaml'
        self.flist = self.root / 'sources.f'
        self.flist.write_text('cc_binary_to_gray.sv\ncc_binary_to_gray_spec.sv\n')
        self.builddir = tmp_path / 'build'
        self.dut = 'cc_binary_to_gray'
        self.backend = 'sv2lean'

    def lean(self, cmd):
        """Run `prepare`, or `prove --backend sv2lean`."""
        return self.run(cmd, self.dut, '--scope', self.scope, '--flist', self.flist,
                        '--builddir', self.builddir, '--sv2lean', SV2LEAN, '--lake', lake(),
                        *(['--backend', 'sv2lean'] if cmd == 'prove' else []))


def statuses(report):
    return {o['obligation']: o['status'] for o in report['obligations'] if 'obligation' in o}


@pytest.mark.sv2lean_only
def test_prepare_writes_propositions_and_a_scaffold(tmp_path):
    run = Run(tmp_path)
    rc, out = run.lean('prepare')
    assert rc == 0, out
    free = run.builddir / 'cc_binary_to_gray' / 'free'
    propositions = (free / 'lean' / 'Propositions.lean').read_text()
    scaffold = (free / 'Proofs.scaffold.lean').read_text()
    for t in ('domain_determinism', 'determinism', 'domain', 'legal_nonempty', 'conformance'):
        assert 'def {} : Prop :='.format(t) in propositions
        assert 'theorem {0} : Propositions.{0} := by'.format(t) in scaffold
    assert scaffold.count('\n  sorry\n') == 5
    assert not (free / 'PREPARE.md').exists()
    harness = run.builddir / 'cc_binary_to_gray' / 'harnesses' / 'conformance' / 'top.sv'
    assert 'module pf_conformance' in harness.read_text()
    # prepare proves nothing: its report does not replace that of prove.
    assert (run.builddir / 'cc_binary_to_gray' / 'prepare_report.json').is_file()
    assert not (run.builddir / 'cc_binary_to_gray' / 'report.json').exists()


@pytest.mark.sv2lean_only
def test_checked_in_proofs_are_accepted_for_every_legal_width(tmp_path):
    run = Run(tmp_path)
    rc, out = run.lean('prove')
    assert rc == 0, out
    report = run.report()
    assert report['claim'] == VERIFIED
    assert statuses(report) == {ob: 'PROVEN' for ob in OBLIGATIONS}
    assert report['coverage']['parameters'] == {'Width': {'binding': 'free',
                                                          'sv_type': 'int unsigned'}}
    [legal] = report['coverage']['legality']['assumptions']
    line = 1 + (run.root / 'cc_binary_to_gray_spec.sv').read_text().split(
        'legal_width:')[0].count('\n')
    assert legal['id'] == 'legal_width'
    assert legal['source'].endswith('cc_binary_to_gray_spec.sv:{}:5'.format(line))
    assert report['domain']['scope_grid_unused'] == {'Width': {'range': [1, 64]}}
    # One free job, never one per configuration.
    assert {o.get('config') for o in report['obligations']} - {None} == {'free'}


@pytest.mark.sv2lean_only
def test_a_wrong_rtl_bit_is_not_accepted_while_the_spec_is_unchanged(tmp_path):
    run = Run(tmp_path)
    run.mutate('cc_binary_to_gray.sv', 'assign z_o   = a_i ^ a_ext[Width:1];',
               'assign z_o   = a_i | a_ext[Width:1];')
    rc, out = run.lean('prove')
    assert rc != 0
    report = run.report()
    assert report['claim'] == UNVERIFIED
    assert statuses(report)['conformance'] != 'PROVEN'


@pytest.mark.sv2lean_only
def test_a_changed_legality_invalidates_the_proofs(tmp_path):
    """The propositions are regenerated from the spec on every run: a proof of the old ones does
    not prove the new ones."""
    run = Run(tmp_path)
    run.mutate('cc_binary_to_gray_spec.sv', "Width <= 32'h7FFF_FFFF", "Width <= 32'hFFFF_FFFF")
    rc, out = run.lean('prove')
    assert rc != 0
    assert run.report()['claim'] == UNVERIFIED


@pytest.mark.sv2lean_only
def test_the_scaffold_and_a_missing_proof_are_not_accepted(tmp_path):
    run = Run(tmp_path)
    assert run.lean('prepare')[0] == 0
    shutil.copy(str(run.builddir / 'cc_binary_to_gray' / 'free' / 'Proofs.scaffold.lean'),
                str(run.root / 'lean_proofs' / 'Proofs.lean'))
    rc, _ = run.lean('prove')
    assert rc != 0
    st = statuses(run.report())
    assert st['conformance'] == 'MISSING' and st['spec.domain'] == 'MISSING'
    (run.root / 'lean_proofs' / 'Proofs.lean').unlink()
    rc, _ = run.lean('prove')
    assert rc != 0
    assert statuses(run.report())['conformance'] == 'MISSING'


@pytest.mark.sv2lean_only
def test_a_sequential_ip_is_skipped(tmp_path):
    run = FixtureRun(tmp_path, 'counter', 'fixture_counter', 'sv2lean')
    rc, out = run.run('prove', run.dut, '--scope', run.scope, '--flist', run.flist,
                      '--builddir', run.builddir, '--backend', 'sv2lean', '--sv2lean', SV2LEAN)
    assert rc == 0
    assert 'skipped: the sv2lean backend does not check sequential IPs' in out
