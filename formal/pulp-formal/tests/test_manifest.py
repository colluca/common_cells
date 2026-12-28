# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""Manifests: loading them, and running `prove` on every IP they list."""

import json
from pathlib import Path

import pytest

from pulp_formal.manifest import ManifestError, load_manifest
from pulp_formal.report import (ERROR, FAILED, PARTIALLY_VERIFIED, UNVERIFIED,
                                VERIFIED_FOR_DECLARED_CONFIGURATIONS)

from test_composition import PAIR

PICK_IPS = ('fixture_pick', 'fixture_pick_pair')
# The shared scope of the fixture is that of fixture_pick_pair; fixture_pick has a predicate spec.
SCOPES = {'fixture_pick': 'pick_scope.yaml', 'fixture_pick_pair': 'scope.yaml'}


def write(path, text):
    path.write_text(text)
    return path


def test_scopes_are_relative_to_the_manifest(tmp_path):
    (tmp_path / 'm').mkdir()
    path = write(tmp_path / 'm' / 'manifest.yaml',
                 'ips:\n'
                 '  - {dut: a, scope: a/scope.yaml}\n'
                 '  - {dut: b, scope: /abs/scope.yaml, spec: b_predicate}\n')
    assert load_manifest(path) == [
        {'dut': 'a', 'scope': tmp_path / 'm' / 'a' / 'scope.yaml', 'spec': None},
        {'dut': 'b', 'scope': Path('/abs/scope.yaml'), 'spec': 'b_predicate'}]


@pytest.mark.parametrize('text, error', [
    ('', 'single key `ips`'),
    ('ips: []\nother: 1\n', 'single key `ips`'),
    ('ips: []\n', 'non-empty list'),
    ('ips: [a]\n', r'ips\[0\]: expected a mapping'),
    ('ips: [{dut: a}]\n', "missing keys \\['scope'\\]"),
    ('ips: [{dut: a, scope: s, params: x}]\n', "unknown keys \\['params'\\]"),
    ('ips: [{dut: a, scope: 1}]\n', r'ips\[0\]\.scope: expected a non-empty string'),
    ('ips: [{dut: a, scope: s}, {dut: a, scope: t}]\n', r'ips\[1\]: duplicate DUT a'),
    ('ips: [\n', 'while parsing'),
])
def test_invalid_manifest(tmp_path, text, error):
    with pytest.raises(ManifestError, match=error):
        load_manifest(write(tmp_path / 'manifest.yaml', text))


def test_missing_manifest(tmp_path):
    with pytest.raises(ManifestError, match='No such file'):
        load_manifest(tmp_path / 'manifest.yaml')


@pytest.mark.parametrize('extra, error', [
    (['fixture_pick'], 'no DUT, --scope or --spec'),
    (['--scope', 'scope.yaml'], 'no DUT, --scope or --spec'),
    (['--spec', 'x'], 'no DUT, --scope or --spec'),
])
def test_manifest_excludes_single_ip_arguments(pick, extra, error):
    manifest = write(pick.root / 'manifest.yaml',
                     'ips: [{dut: fixture_pick, scope: scope.yaml}]\n')
    with pytest.raises(SystemExit, match=error):
        pick.run('prove', '--manifest', manifest, '--flist', pick.flist, *extra)


def test_dut_or_manifest_is_required(pick):
    with pytest.raises(SystemExit, match='give a DUT and --scope, or --manifest'):
        pick.run('prove', '--flist', pick.flist)
    with pytest.raises(SystemExit, match='give a DUT and --scope, or --manifest'):
        pick.run('prove', 'fixture_pick', '--flist', pick.flist)


def prove_manifest(pick, entries):
    write(pick.root / SCOPES['fixture_pick'],
          'spec_kind: predicate\nparameters:\n  Width: {range: [2, 4]}\n')
    manifest = write(pick.root / 'manifest.yaml', 'ips:\n' + ''.join(
        '  - {{dut: {}, scope: {}}}\n'.format(dut, scope) for dut, scope in entries))
    rc, out = pick.run('prove', '--manifest', manifest, '--flist', pick.flist,
                       '--builddir', pick.builddir)
    reports = {dut: json.loads((pick.builddir / dut / 'report.json').read_text())
               for dut, _ in entries}
    return rc, out, reports


def test_every_ip_is_proven(pick):
    rc, out, reports = prove_manifest(pick, list(SCOPES.items()))
    assert rc == 0
    assert {dut: r['claim'] for dut, r in reports.items()} == dict.fromkeys(
        PICK_IPS, VERIFIED_FOR_DECLARED_CONFIGURATIONS)
    assert out.splitlines()[-1] == '2 of 2 IPs accepted'


def test_one_failing_ip_fails_the_run_but_not_the_others(pick):
    # Wrong for one width only.
    pick.mutate(PAIR, "hi_valid ? hi : 1'b0", 'hi_valid ? hi : Width == 3')
    rc, out, reports = prove_manifest(pick, list(SCOPES.items()))
    assert rc != 0
    assert reports['fixture_pick']['claim'] == VERIFIED_FOR_DECLARED_CONFIGURATIONS
    assert reports['fixture_pick_pair']['claim'] == PARTIALLY_VERIFIED
    assert FAILED in {o['status'] for o in reports['fixture_pick_pair']['obligations']}
    assert out.splitlines()[-1] == '1 of 2 IPs accepted; not accepted: fixture_pick_pair'


def test_invalid_scope_is_reported_for_its_ip_only(pick):
    rc, out, reports = prove_manifest(pick, [('fixture_pick', SCOPES['fixture_pick']),
                                             ('fixture_pick_pair', 'missing.yaml')])
    assert rc != 0
    assert reports['fixture_pick']['claim'] == VERIFIED_FOR_DECLARED_CONFIGURATIONS
    pair = reports['fixture_pick_pair']
    assert pair['ip'] == 'fixture_pick_pair' and pair['claim'] == UNVERIFIED
    assert [(o['id'], o['status']) for o in pair['obligations']] == [('scope', ERROR)]
