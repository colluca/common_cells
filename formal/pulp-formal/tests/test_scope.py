# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""Scope validation."""

import pytest

from pulp_formal import scope as sc


def load(fx, dut='fixture_lzc', spec=None):
    return sc.load_scope(fx.scope, fx.flist, dut, spec)


def test_fixture_scope_loads(fx):
    s = load(fx)
    assert (s['dut'], s['spec'], s['flist']) == ('fixture_lzc', 'fixture_lzc_spec', fx.flist)
    configs = list(sc.configurations(s))
    assert len(configs) == 16
    # Parameter names are sorted, whatever their order in the file.
    assert sc.config_id(configs[0]) == 'Leading=0,Width=1'


def test_omitted_fields_take_the_strictest_default(fx):
    assert load(fx)['fragment'] == 'combinational'


def test_spec_kind_defaults_to_executable(fx):
    assert load(fx)['spec_kind'] == 'executable'


@pytest.mark.parametrize('text', [
    'spec_kind: rtl\n',                  # parameters omitted
    'spec_kind: rtl\nparameters: {}\n',  # no parameters listed
])
def test_scope_without_parameters_has_one_default_configuration(text):
    s = sc.parse_scope(text)
    assert s['parameters'] == {}
    configs = list(sc.configurations(s))
    assert configs == [{}]
    assert (sc.config_id(configs[0]), sc.config_dirname(configs[0])) == ('default', 'default')


def test_empty_scope_takes_every_default():
    for text in ('', '# Only a comment.\n'):
        s = sc.parse_scope(text)
        assert (s['spec_kind'], s['fragment'], s['parameters']) == (
            'executable', 'combinational', {})


def test_sequential_scope_defaults_to_the_common_cells_clock_and_reset():
    s = sc.parse_scope('fragment: sequential\n')
    assert (s['clock'], s['reset']) == ('clk_i', {'port': 'rst_ni', 'active': 'low'})
    s = sc.parse_scope('fragment: sequential\nclock: clk\nreset: {port: rst, active: high}\n')
    assert (s['clock'], s['reset']) == ('clk', {'port': 'rst', 'active': 'high'})
    assert 'clock' not in sc.parse_scope('') and 'reset' not in sc.parse_scope('')


@pytest.mark.parametrize('edit, message', [
    # Structure, checked by scope.schema.json.
    (lambda s: s.update(extra=1), r"^data must not contain {'extra'}"),
    (lambda s: s.update(parameters=None), r'^data\.parameters must be object'),
    (lambda s: s['parameters']['Width'].update(rnge=[1, 2]),
     r"^data\.parameters\.Width must not contain {'rnge'}"),
    (lambda s: s['parameters'].update(Width=[1, 1]), r'^data\.parameters\.Width .* unique'),
    (lambda s: s['parameters'].update(Width=['1; rm -rf']),
     r'^data\.parameters\.Width\[0\] must match pattern'),
    (lambda s: s['parameters'].update(Leading=[True]),
     r'^data\.parameters\.Leading\[0\] must be integer or string'),
    # Features this runner does not support yet.
    (lambda s: s.update(fragment='pipelined'), r'^data\.fragment '),
    (lambda s: s.update(spec_kind='model'), r'^data\.spec_kind '),
    # Checked by load_scope.
    (lambda s: s['parameters'].update(Width={'range': [4, 2]}), 'empty range'),
])
def test_invalid_scopes_are_rejected(fx, edit, message):
    fx.edit_scope(edit)
    with pytest.raises(sc.ScopeError, match=message):
        load(fx)


def test_spec_module_can_be_named(fx):
    assert load(fx, spec='golden_lzc')['spec'] == 'golden_lzc'


def test_rtl_as_spec_is_its_own_spec(fx):
    fx.edit_scope(lambda s: s.update(spec_kind='rtl'))
    for spec in (None, 'fixture_lzc'):
        s = load(fx, spec=spec)
        assert (s['spec_kind'], s['spec']) == ('rtl', 'fixture_lzc')
    with pytest.raises(sc.ScopeError, match='its own spec'):
        load(fx, spec='fixture_lzc_spec')


def test_invalid_yaml_is_rejected():
    with pytest.raises(sc.ScopeError, match='invalid YAML'):
        sc.parse_scope('parameters: {Width: [1')


def test_missing_file_list_is_rejected(fx):
    fx.flist.unlink()
    with pytest.raises(sc.ScopeError, match='file list does not exist'):
        load(fx)
