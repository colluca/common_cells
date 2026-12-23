# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""The translator regenerates the hand translations: the functions it emits for
`cc_binary_to_gray`, its spec and the counter fixture compile, and Lean proves them equal to
`SVCoreTests`'s for every parameter value (tests/lean/RegenHand.lean)."""

from conftest import HERE, REPO, lean_build, needs_lake, translate

GRAY = [REPO / 'src' / 'cc_binary_to_gray.sv',
        REPO / 'formal' / 'specs' / 'cc_binary_to_gray' / 'cc_binary_to_gray_spec.sv']
COUNTER = [REPO / 'formal' / 'pulp-formal' / 'tests' / 'fixtures' / 'counter' / d / f
           for d, f in (('rtl', 'fixture_counter.sv'), ('spec', 'fixture_counter_spec.sv'))]


@needs_lake
def test_regenerated_programs_equal_the_m0_hand_translations(tmp_path):
    translate(tmp_path, {}, ['cc_binary_to_gray', 'cc_binary_to_gray_spec'], files=GRAY,
              out=tmp_path / 'gray')
    # The counter's RTL states a concurrent property: listed, not translated.
    _, man, _ = translate(tmp_path, {}, ['fixture_counter', 'fixture_counter_spec'],
                          files=COUNTER, out=tmp_path / 'counter')
    assert [p['label'] for m in man['modules'] for p in m['untranslated_properties']] == \
        ['counts']
    rc, log = lean_build(tmp_path / 'lean', [tmp_path / 'gray', tmp_path / 'counter'],
                         [HERE / 'lean' / 'RegenHand.lean'])
    assert rc == 0, log[-3000:]
    assert 'RegenHand' in log
