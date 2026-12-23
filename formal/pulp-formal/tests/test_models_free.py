# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""The shared parameterized models: one builder for every binding of the parameters.

A model's top declares the DUT's parameter port list as written in its source and forwards it
to the instances by name. A concrete binding (Yosys, Jasper) differs from the free one (Lean)
only in the defaults of the public parameters. These tests need no backend: they read the
declarations with slang's syntax (pyslang) and elaborate the generated tops with slang."""

import re
import shutil
from pathlib import Path

import pytest

from conftest import FIXTURES
from pulp_formal import bind, frontend, gate, models
from pulp_formal.backends import CONCRETE, FREE
from pulp_formal.report import FAILED, PROVEN, UNSUPPORTED
from pulp_formal.scope import configurations, load_scope

REPO = Path(__file__).resolve().parents[3]

# (fixture directory or None for the repository, DUT); the repository's IP is read from a
# command file written by the test.
CASES = [('lzc', 'fixture_lzc'), ('counter', 'fixture_counter'), ('fifo', 'fixture_fifo'),
         (None, 'cc_binary_to_gray')]


def job_of(tmp_path, fixture, dut, cfg=None, binding=FREE):
    if fixture is None:
        flist = tmp_path / 'sources.f'
        spec_dir = REPO / 'formal' / 'specs' / 'cc_binary_to_gray'
        flist.write_text('{}\n{}\n'.format(REPO / 'src' / 'cc_binary_to_gray.sv',
                                         spec_dir / 'cc_binary_to_gray_spec.sv'))
        scope = load_scope(spec_dir / 'scope.yaml', flist, dut)
    else:
        root = tmp_path / 'ip'
        if not root.exists():
            shutil.copytree(str(FIXTURES / fixture), str(root))
        scope = load_scope(root / 'scope.yaml', root / 'sources.f', dut)
    return gate.Job(scope, cfg or {}, tmp_path / binding, ['yosys'], ['sby'], 60,
                    binding=binding)


def models_of(job, design):
    out = {}
    for ob in gate.OBLIGATIONS[job.scope['spec_kind']]:
        if ob in models.OBLIGATIONS:
            name = models.OBLIGATIONS[ob]
            out[name] = models.build(job, design, name)
    return out


def declare(job):
    """The Design of the free `job`, as the gate reads it."""
    return frontend.declare(job, bind.free(job))


@pytest.mark.parametrize('fixture,dut', CASES)
def test_concrete_and_free_models_differ_only_in_parameter_defaults(tmp_path, fixture, dut):
    free = job_of(tmp_path, fixture, dut)
    design = declare(free)
    cfgs = list(configurations(free.scope))
    for cfg in (cfgs[0], cfgs[-1]):
        concrete = job_of(tmp_path, fixture, dut, cfg, CONCRETE)
        free_models, concrete_models = models_of(free, design), models_of(concrete, design)
        assert free_models.keys() == concrete_models.keys()
        decls = design.decls[dut]
        for name, f in free_models.items():
            c = concrete_models[name]
            assert (f.roles, f.targets, f.cover, f.strip, f.independent) == \
                (c.roles, c.targets, c.cover, c.strip, c.independent)
            top = c.top
            for p in decls.params:
                if p.public and p.name in cfg:
                    assert top.count(p.declaration(cfg[p.name])) == 1, (name, p)
                    top = top.replace(p.declaration(cfg[p.name]), p.declaration())
            assert top == f.top, name
            # Parameters are forwarded by name, never given values in an instantiation.
            assert not re.search(r'\.\w+\((?!\w+\))', ' '.join(
                re.findall(r'#\((.*?)\) i_', f.top))), name


def test_concrete_tops_elaborate_with_the_values_of_the_configuration(tmp_path):
    """slang elaborates each concrete top of cc_binary_to_gray with the instances at the
    configuration's values and the ports as wide as the DUT's (the role of the old integer
    widths)."""
    pyslang = pytest.importorskip('pyslang')
    from pyslang import ast, syntax
    free = job_of(tmp_path, None, 'cc_binary_to_gray')
    design = declare(free)
    for width in (1, 7, 64):
        job = job_of(tmp_path, None, 'cc_binary_to_gray', {'Width': width}, CONCRETE)
        for name, model in models_of(job, design).items():
            opts = ast.CompilationOptions()
            # slang keeps views of these strings: they must outlive the compilation.
            top_name = 'pf_' + name
            opts.topModules = {top_name}
            comp = ast.Compilation(pyslang.Bag([opts]))
            sources = [(REPO / 'src' / 'cc_binary_to_gray.sv').read_text(),
                       (REPO / 'formal' / 'specs' / 'cc_binary_to_gray' /
                        'cc_binary_to_gray_spec.sv').read_text(), model.top]
            tree = syntax.SyntaxTree.fromText('\n'.join(sources))
            comp.addSyntaxTree(tree)
            [top] = comp.getRoot().topInstances
            assert not [d for d in comp.getAllDiagnostics() if d.isError()], name
            assert {p.name: p.type.bitWidth for p in top.body.portList} == {'in_a_i': width}
            for m in top.body:
                if m.kind == ast.SymbolKind.Instance:
                    [w] = [p for p in m.body.parameters if p.name == 'Width']
                    assert str(w.value) == "32'd{}".format(width)


def test_free_interface_of_cc_binary_to_gray_is_proven(tmp_path):
    job = job_of(tmp_path, None, 'cc_binary_to_gray')
    design = declare(job)
    res = frontend.free_interface(design, 'executable')
    assert res['status'] == PROVEN, res
    assert "parameters ['Width'], free" in res['detail']


def test_free_interface_distinguishes_text_from_mismatch(tmp_path):
    job = job_of(tmp_path, 'lzc', 'fixture_lzc')
    spec = tmp_path / 'ip' / 'spec' / 'fixture_lzc_spec.sv'
    text = spec.read_text()
    m = re.search(r'output\s+logic\s+(\[[^\]]*\])\s+cnt_o', text)
    assert m, 'anchor'
    # The same width written differently: not proven equal, not refuted either.
    spec.write_text(text.replace(m.group(0), m.group(0).replace(m.group(1), '[(' + m.group(1)[
        1:-1].split(':')[0] + '):0]')))
    res = frontend.free_interface(declare(job), 'executable')
    assert res['status'] == UNSUPPORTED, res
    # A port the DUT does not have is a genuine mismatch.
    spec.write_text(text.replace(m.group(0), m.group(0) + ',\n  output logic extra_o'))
    res = frontend.free_interface(declare(job), 'executable')
    assert res['status'] == FAILED, res


def test_free_design_refuses_bound_child_specs(tmp_path):
    job = job_of(tmp_path, 'pick', 'fixture_pick_pair')
    with pytest.raises(bind.BindError) as e:
        bind.free(job)
    assert e.value.status == UNSUPPORTED and 'fixture_pick' in str(e.value)
