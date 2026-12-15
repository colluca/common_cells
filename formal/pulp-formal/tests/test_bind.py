# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""How specs are bound to submodules, without running any tool."""

import json

import pytest

from pulp_formal import bind, slang


def test_bind_statements():
    text = bind.source([
        bind.Binding('child', 'child_spec', 'properties', ('N', 'data_t'), ('a_i',)),
        bind.Binding('leaf', 'leaf_spec', 'executable', (), ('a_i', 'b_i')),
    ])
    assert text.splitlines()[1:] == [
        'bind child child_spec #(.N(N), .data_t(data_t)) i_pf_spec (.*);',
        'bind leaf leaf_spec i_pf_spec (.a_i(a_i), .b_i(b_i));',
    ]


def test_sources_of_a_file_list(tmp_path):
    (tmp_path / 'sub').mkdir()
    for name in ('a.sv', 'sub/b.sv', 'sub/c.v'):
        (tmp_path / name).write_text('')
    (tmp_path / 'sub' / 'more.f').write_text('b.sv\nc.v  // a comment\n')
    flist = tmp_path / 'top.f'
    flist.write_text('+incdir+inc\n+define+X=1\n/* a.sv\n */ a.sv\n-F sub/more.f\n'
                     'missing.sv\n')
    # Paths in a command file are relative to it, and missing files are left to slang.
    assert slang.sources(flist) == [tmp_path / n for n in ('a.sv', 'sub/b.sv', 'sub/c.v')]


def test_file_list_with_unknown_option_is_an_error(tmp_path):
    flist = tmp_path / 'top.f'
    flist.write_text('-y lib\na.sv\n')
    with pytest.raises(slang.FileListError, match='option -y'):
        slang.sources(flist)


def test_instances_in_the_ast():
    def instance(name, definition, members):
        return {'kind': 'Instance', 'name': name,
                'body': {'definition': '1 ' + definition, 'members': members}}

    leaf = instance('i_leaf', 'leaf', [
        {'kind': 'Port', 'name': 'a_i', 'direction': 'In'},
        {'kind': 'Parameter', 'name': 'N', 'isLocal': False},
        {'kind': 'Parameter', 'name': 'M', 'isLocal': True},
        {'kind': 'TypeParameter', 'name': 'data_t', 'isLocal': False}])
    top = instance('top', 'top', [
        {'kind': 'Port', 'name': 'z_o', 'direction': 'Out'},
        {'kind': 'GenerateBlockArray', 'members': [{'kind': 'GenerateBlock',
                                                    'members': [leaf, leaf]}]}])
    output = '#DZ banner\n' + json.dumps({'kind': 'Root', 'members': [top]}) + '\nmore\n'
    [found] = slang.parse_ast(output).instances
    assert (found.definition, found.ports) == ('top', {'z_o': 'Out'})
    assert [i.definition for i in found.descendants()] == ['leaf', 'leaf']
    child = found.instances[0]
    assert (child.ports, child.params) == ({'a_i': 'In'}, ['N', 'data_t'])
