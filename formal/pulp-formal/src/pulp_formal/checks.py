# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""Whether the setup of a configuration is valid, before any proof: the interface, fragment,
spec.determinism and spec.domain obligations, decided on the elaborated netlists of the DUT,
with the specs of its submodules bound, and of the spec (`elaboration.py`).

The spec module's own assumptions are its environment: they define its input domain. Its
other properties, and those of the instances inside it, define what the spec allows. The
checks show that the spec is a well-defined function or predicate on its domain, and that
its domain is a non-empty set of inputs of the DUT.
"""

import shutil

from . import yosys
from .report import ERROR, FAILED, PROVEN, TIMEOUT, UNSUPPORTED
from .util import run_cmd

CHECK_OBLIGATIONS = ('interface', 'fragment', 'spec.determinism', 'spec.domain')


def _compare(a_to_b, sat):
    """Commands comparing two copies of the flattened spec `pf_a`, whose undefined and
    undriven bits are free values chosen independently in each copy. `a_to_b` are the
    commands that make copy a assume what copy b asserts; `sat` proves the result."""
    return (['copy pf_a pf_b'] + a_to_b +
            ['setundef -undriven -anyseq pf_a',
             'setundef -undriven -anyseq pf_b',
             'miter -equiv -flatten -make_outputs pf_a pf_b pf_det',
             'hierarchy -top pf_det'] + yosys.LOWER_PROPERTIES + [
             # $anyseq cells are free variables of a time step, hence -seq 1.
             sat + ' pf_det'])


def render_checks(job, spec_il, outputs):
    """Yosys script checking the spec, loaded from its saved netlist `spec_il`. `outputs`
    are the output ports of the DUT if the spec is a property spec, whose domain must not
    depend on them; None otherwise.

    Two copies of the spec, whose undefined bits are resolved independently, must agree:
    first on the domain, then, within the domain, on every output and property. Resolving all
    undefined bits uniformly (all 0 vs all 1) would not be enough: an output such as u1 ^ u2
    agrees on both and still depends on them."""
    lines = [
        'read_rtlil {}'.format(spec_il),
        'rename {} pf_a'.format(job.scope['spec']),
        'design -save spec',
        # The domain: the assumptions of the spec module itself.
        'chformal -assert -remove',
        'chformal -assume -remove * pf_a %d',
        'hierarchy -top pf_a',
        'flatten',
        'design -save domain',
    ] + _compare(['chformal -assume -assume2assert pf_b'],
                 'tee -o determinism_domain.log sat -seq 1 -set-assumes -prove-asserts') + [
        # Any input in the domain.
        'design -load domain',
        'setundef -undriven -anyseq',
    ] + yosys.LOWER_PROPERTIES + [
        'tee -o domain.log sat -seq 1 -set-assumes pf_a',
    ]
    if outputs:
        lines += ['design -load domain'] + yosys.LOWER_PROPERTIES + [
                  # The union of the outputs, its forward cone, and the assumptions in it.
                  'tee -o domain_cone.log select -count {} %co* t:$assume %i'.format(' '.join(
                      ['w:' + outputs[0]] + ['w:{} %u'.format(o) for o in outputs[1:]]))]
    lines += ['design -load spec', 'hierarchy -top pf_a', 'flatten'] + _compare(
        ['chformal -assert -assert2assume pf_a', 'chformal -assume -assume2assert pf_b'],
        'tee -o determinism.log sat -seq 1 -set-assumes -prove-asserts -prove trigger 0')
    return '\n'.join(lines + [''])


def run_checks(job, design, obligations):
    """{obligation: result} for `obligations`, on the elaborated netlists `design`
    (elaboration.Design)."""
    wd = job.workdir / 'checks'
    # Results of an earlier run must not be read as those of this one.
    shutil.rmtree(str(wd), ignore_errors=True)
    wd.mkdir(parents=True)
    ev = str(wd / 'checks.log')
    kind = job.scope['spec_kind']
    outputs = (sorted(n for n, (d, _) in design.ports.items() if d == 'output')
               if kind == 'properties' else None)
    (wd / 'checks.ys').write_text(render_checks(job, design.spec_il, outputs))
    rc, out = run_cmd(job.yosys + ['-q', '-l', 'checks.log', 'checks.ys'], wd, job.timeout)
    check = {
        'interface': lambda: _interface(design.dut, design.spec, kind, ev),
        'fragment': lambda: _fragment(design.dut, design.spec, ev),
        'spec.determinism': lambda: _determinism(wd, rc, out, ev),
        'spec.domain': lambda: _domain(wd, outputs, rc, out, ev),
    }
    return {ob: check[ob]() for ob in obligations}


def expected_spec_ports(dut_ports, kind):
    """The ports the spec must have: those of the DUT for an executable spec. For a property
    spec, every port of the DUT as an input: the proofs connect the outputs of the DUT to the
    spec, whose assertions check them."""
    if kind == 'executable':
        return dict(dut_ports)
    return {n: ('input', w) for n, (_, w) in dut_ports.items()}


def _interface(dut, spec, kind, ev):
    """The ports of the spec, with their directions and widths, are exactly those that the
    particular kind of spec requires for this DUT (see `expected_spec_ports`)."""
    if kind == 'properties' and not any(d == 'output' for d, _ in dut.ports.values()):
        return {'status': FAILED, 'evidence': ev, 'detail': 'the DUT has no outputs'}
    expected = expected_spec_ports(dut.ports, kind)
    if spec.ports == expected:
        ports = {n: '{} {}'.format(d, w) for n, (d, w) in sorted(dut.ports.items())}
        return {'status': PROVEN, 'detail': 'ports {}'.format(ports), 'evidence': ev}
    diff = sorted(set(expected.items()) ^ set(spec.ports.items()))
    return {'status': FAILED, 'evidence': ev,
            'detail': 'spec ports {} differ from the {} ports {} required by DUT ports {}; '
                      'mismatching: {}'.format(spec.ports, kind, expected, dut.ports, diff)}


def _fragment(dut, spec, ev):
    """Neither design has state, so a one-step proof covers every input. Their only formal
    cells are assertions and assumptions, and messages: no cover statements, no clocked
    properties, no free or constrained values. An initial property has a constant condition,
    so checking it in the single step checks it."""
    problems = []
    for who, netlist in (('DUT', dut), ('spec', spec)):
        state = yosys.state_cells(netlist.cells)
        if state:
            problems.append('{} has state cells {}'.format(who, state))
        other = [c for c in yosys.formal_cells(netlist.cells)
                 if c not in (yosys.PROPERTY, '$print')]
        if other:
            problems.append('{} has formal cells {}'.format(who, other))
        flavors = sorted({p.flavor for p in netlist.properties} - set(yosys.PROPERTY_FLAVORS))
        if flavors:
            problems.append('{} has properties of flavor {}'.format(who, flavors))
        if any(p.clocked for p in netlist.properties):
            problems.append('{} has clocked properties'.format(who))
    if problems:
        return {'status': UNSUPPORTED, 'evidence': ev,
                'detail': '; '.join(problems) + ' (only stateless combinational designs, '
                          'with immediate assertions and assumptions, are supported)'}
    return {'status': PROVEN, 'evidence': ev,
            'detail': 'no state in DUT or spec, and only immediate assertions and assumptions'}


def _sat(log, rc, out, ev, success, failure):
    """The verdict of a `sat` run logged to `log`, by a Yosys run that returned `rc` and
    printed `out`: PROVEN, with the detail `success[1]`, if `sat` printed `success[0]`;
    FAILED, with `failure[1]`, if it printed `failure[0]`."""
    text = log.read_text() if log.exists() else ''
    if success[0] in text:
        return {'status': PROVEN, 'detail': success[1], 'evidence': str(log)}
    if failure[0] in text:
        return {'status': FAILED, 'detail': failure[1], 'evidence': str(log)}
    return _no_result(log, rc, out, ev)


def _no_result(log, rc, out, ev):
    if rc is None:
        return {'status': TIMEOUT, 'detail': 'yosys timed out', 'evidence': ev}
    return {'status': ERROR, 'evidence': ev,
            'detail': 'no result in {}: {}'.format(log.name, out.strip()[-2000:])}


def _determinism(wd, rc, out, ev):
    """The spec does not depend on how its undefined and undriven bits are resolved: its
    domain does not, and within its domain, neither do its outputs or the properties that it
    states. So the spec defines a single function or predicate on its domain."""
    domain = _sat(wd / 'determinism_domain.log', rc, out, ev,
                  (yosys.SAT_SUCCESS, ''),
                  (yosys.SAT_FAIL, 'the domain of the spec depends on undefined bits'))
    if domain['status'] != PROVEN:
        return domain
    return _sat(wd / 'determinism.log', rc, out, ev,
                (yosys.SAT_SUCCESS, 'the domain of the spec, and its outputs and properties '
                                    'within it, do not depend on undefined bits'),
                (yosys.SAT_FAIL, 'some output or property of the spec is undefined for some '
                                 'input in its domain'))


def _domain(wd, outputs, rc, out, ev):
    """The domain of the spec is a non-empty set of inputs of the DUT: some input satisfies
    the spec module's own assumptions, and those of a property spec do not depend on the
    outputs of the DUT, which would make them constrain the DUT instead of its inputs."""
    if outputs:
        log = wd / 'domain_cone.log'
        text = log.read_text().strip() if log.exists() else ''
        if text != '0 objects.':
            if text.endswith('objects.'):
                return {'status': FAILED, 'evidence': str(log),
                        'detail': 'an assumption of the spec depends on an output of the DUT '
                                  '({})'.format(', '.join(outputs))}
            return _no_result(log, rc, out, ev)
    return _sat(wd / 'domain.log', rc, out, ev,
                (yosys.SAT_MODEL, 'some input satisfies the assumptions of the spec' +
                 (', which depend on inputs of the DUT only' if outputs else '')),
                (yosys.SAT_NO_MODEL, 'no input satisfies the assumptions of the spec: its '
                                     'domain is empty'))
