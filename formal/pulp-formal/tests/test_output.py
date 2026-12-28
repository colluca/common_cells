# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""The files that a run writes to the output directory of an IP."""

import json
import re
from pathlib import Path

import pytest

from pulp_formal.report import VERIFIED_FOR_DECLARED_CONFIGURATIONS

HARNESSES = {'spec.domain_determinism', 'spec.determinism', 'spec.domain', 'conformance'}


@pytest.fixture
def fx(fx):
    """The fixture IP, with a single value of its other parameter."""
    fx.edit_scope(lambda s: s['parameters'].update(Leading=[1]))
    return fx


def names(path):
    return {p.name for p in path.iterdir()}


def test_configurations_share_the_harnesses(fx):
    rc, report = fx.prove('2,3')
    assert rc == 0 and report['claim'] == VERIFIED_FOR_DECLARED_CONFIGURATIONS
    out = fx.builddir / fx.dut
    assert names(out) == {'report.json', 'harnesses', 'Leading-1_Width-2', 'Leading-1_Width-3'}
    assert names(out / 'harnesses') == HARNESSES
    for ob in HARNESSES:
        assert names(out / 'harnesses' / ob) == {'top.sv', 'roles.json'}
    roles = json.loads((out / 'harnesses' / 'spec.domain_determinism' / 'roles.json').read_text())
    assert roles == [{'action': 'remove', 'flavor': 'assert', 'instance': ''},
                     {'action': 'to_assert', 'flavor': 'assume', 'instance': 'i_b'}]
    # Every file that the report gives as evidence is there.
    evidence = [o['evidence'] for o in report['obligations'] if o.get('evidence')]
    assert evidence and all(Path(e).is_file() for e in evidence)


@pytest.mark.yosys_only
def test_yosys_sets_the_parameters_of_the_shared_harness(fx):
    fx.prove('2,3')
    out = fx.builddir / fx.dut
    for width in (2, 3):
        cfg = out / 'Leading-1_Width-{}'.format(width)
        assert names(cfg) == {'bind', 'frontend'} | HARNESSES
        for ob in HARNESSES:
            script = (cfg / ob / 'script.sby').read_text()
            assert '-G Width={} '.format(width) in script
            assert str(out / 'harnesses' / ob / 'top.sv') in script
            # The input of the elaborated harness is that wide.
            model = (cfg / ob / 'sby' / 'model' / 'design.il').read_text()
            assert re.findall(r'wire width (\d+) input', model) == [str(width)]
