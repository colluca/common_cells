# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""Whether the setup of a configuration is valid, before any proof: the interface, fragment
and spec.determinism obligations, checked in one Yosys run."""

from . import harness, yosys
from .report import ERROR, FAILED, PROVEN, TIMEOUT, UNSUPPORTED
from .util import run_cmd

CHECK_OBLIGATIONS = ('interface', 'fragment', 'spec.determinism')


def render_checks(job):
    """Yosys script: dump DUT and spec netlists, then compare two copies of the spec whose
    undefined and undriven bits are free values, chosen independently in each copy."""
    spec_mod = job.scope['spec']
    return '\n'.join([
        'plugin -i slang.so',
        yosys.read_slang(job.scope['flist'], job.cfg, job.scope['dut']),
        'proc',
        'write_json dut.json',
        'design -reset',
        yosys.read_slang(job.scope['flist'], job.cfg, spec_mod),
        'proc',
        'write_json spec.json',
        'rename {} pf_spec_a'.format(spec_mod),
        'copy pf_spec_a pf_spec_b',
        # Resolving all undefined bits uniformly (all 0 vs all 1) is not enough: an output
        # such as u1 ^ u2 agrees on both and still depends on them.
        'setundef -undriven -anyseq pf_spec_a',
        'setundef -undriven -anyseq pf_spec_b',
        'miter -equiv -flatten -make_outputs pf_spec_a pf_spec_b pf_det',
        'hierarchy -top pf_det',
        # $anyseq cells are free variables of a time step, hence -seq 1.
        'tee -o determinism.log sat -seq 1 -prove trigger 0 pf_det',
        ''])


def run_checks(job, obligations):
    """Returns {obligation: result} for `obligations`."""
    wd = job.workdir / 'checks'
    wd.mkdir(parents=True, exist_ok=True)
    (wd / 'checks.ys').write_text(render_checks(job))
    rc, out = run_cmd(job.yosys + ['-q', '-l', 'checks.log', 'checks.ys'], wd, job.timeout)
    ev = str(wd / 'checks.log')
    try:
        dut = yosys.read_netlist(wd / 'dut.json', job.scope['dut'])
        spec = yosys.read_netlist(wd / 'spec.json', job.scope['spec'])
    except (OSError, ValueError, KeyError) as e:
        detail = 'elaboration failed: {}'.format(e if rc == 0 else out.strip()[-2000:])
        status = TIMEOUT if rc is None else ERROR
        return {ob: {'status': status, 'detail': detail, 'evidence': ev}
                for ob in obligations}
    check = {
        'interface': lambda: _interface(dut[0], spec[0], job.scope['spec_kind'], ev),
        'fragment': lambda: _fragment(dut[1], spec[1], ev),
        'spec.determinism': lambda: _determinism(rc, out, wd, ev),
    }
    return {ob: check[ob]() for ob in obligations}


def dut_ports(job):
    """The elaborated ports of the DUT, {name: (direction, width)}, as the checks found
    them."""
    return yosys.read_netlist(job.workdir / 'checks' / 'dut.json', job.scope['dut'])[0]


def expected_spec_ports(dut_ports, kind):
    """The ports the spec must have: those of the DUT for an executable spec. For a property
    spec, every port of the DUT as an input, plus the output `holds_o` (the harnesses
    connect the outputs of the DUT as inputs to the spec)."""
    if kind == 'executable':
        return dict(dut_ports)
    ports = {n: ('input', w) for n, (_, w) in dut_ports.items()}
    ports[harness.HOLDS] = ('output', 1)
    return ports


def _interface(dut_ports, spec_ports, kind, ev):
    """The ports of the spec, with their directions and widths, are exactly those that the
    particular kind of spec requires for this DUT (see `expected_spec_ports`)."""
    if kind == 'properties':
        if harness.HOLDS in dut_ports:
            return {'status': FAILED, 'evidence': ev,
                    'detail': 'the DUT has a port {}, which a property spec needs for its '
                              'result'.format(harness.HOLDS)}
        if not any(d == 'output' for d, _ in dut_ports.values()):
            return {'status': FAILED, 'evidence': ev, 'detail': 'the DUT has no outputs'}
    expected = expected_spec_ports(dut_ports, kind)
    if spec_ports == expected:
        ports = {n: '{} {}'.format(d, w) for n, (d, w) in sorted(dut_ports.items())}
        return {'status': PROVEN, 'detail': 'ports {}'.format(ports), 'evidence': ev}
    diff = sorted(set(expected.items()) ^ set(spec_ports.items()))
    return {'status': FAILED, 'evidence': ev,
            'detail': 'spec ports {} differ from the {} ports {} required by DUT ports {}; '
                      'mismatching: {}'.format(spec_ports, kind, expected, dut_ports, diff)}


def _fragment(dut_cells, spec_cells, ev):
    """Neither design has state or formal cells, so a one-step proof covers every input."""
    problems = []
    for who, found in (('DUT', dut_cells), ('spec', spec_cells)):
        state, formal = yosys.state_cells(found), yosys.formal_cells(found)
        if state:
            problems.append('{} has state cells {}'.format(who, state))
        if formal:
            problems.append('{} has formal cells {}'.format(who, formal))
    if problems:
        return {'status': UNSUPPORTED, 'evidence': ev,
                'detail': '; '.join(problems) + ' (only stateless, assertion-free '
                                                'combinational designs are supported)'}
    return {'status': PROVEN, 'detail': 'no state or formal cells in DUT or spec',
            'evidence': ev}


def _determinism(rc, out, wd, ev):
    """The spec's outputs do not depend on how its undefined and undriven bits are
    resolved, so the spec defines a single expected value for every input: no input makes
    two independently resolved copies of the spec disagree."""
    log = wd / 'determinism.log'
    text = log.read_text() if log.exists() else ''
    if rc is None:
        return {'status': TIMEOUT, 'detail': 'yosys timed out', 'evidence': ev}
    if rc == 0 and yosys.SAT_SUCCESS in text:
        return {'status': PROVEN, 'evidence': str(log),
                'detail': 'spec outputs do not depend on undefined bits'}
    if yosys.SAT_FAIL in text:
        return {'status': FAILED, 'evidence': str(log),
                'detail': 'some spec output is undefined for some input'}
    return {'status': ERROR, 'evidence': ev,
            'detail': 'no determinism result: ' + out.strip()[-2000:]}
