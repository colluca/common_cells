# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""The interface, fragment and spec.determinism obligations, checked in one Yosys run."""

from . import yosys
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


def run_checks(job):
    """Returns {obligation: result} for the obligations in CHECK_OBLIGATIONS."""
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
                for ob in CHECK_OBLIGATIONS}
    return {
        'interface': _interface(dut[0], spec[0], ev),
        'fragment': _fragment(dut[1], spec[1], ev),
        'spec.determinism': _determinism(rc, out, wd, ev),
    }


def _interface(dut_ports, spec_ports, ev):
    """DUT and spec have the same ports, with the same directions and widths."""
    if dut_ports == spec_ports:
        ports = {n: '{} {}'.format(d, w) for n, (d, w) in sorted(dut_ports.items())}
        return {'status': PROVEN, 'detail': 'ports {}'.format(ports), 'evidence': ev}
    diff = sorted(set(dut_ports.items()) ^ set(spec_ports.items()))
    return {'status': FAILED, 'evidence': ev,
            'detail': 'DUT ports {} differ from spec ports {}; mismatching: {}'.format(
                dut_ports, spec_ports, diff)}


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
