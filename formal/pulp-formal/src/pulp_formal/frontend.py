# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""The design of a configuration, as the slang frontend reads it for every backend, and the
obligations decided on it alone: `interface` and `fragment`.

slang's AST gives the modules instantiated inside the DUT, the ports and parameters of their
specs, the properties of the DUT and of the spec, and the packages of the sources. A netlist
that slang builds without the properties gives the widths of the ports and the state. The DUT
and the spec are read with the bind statements of the specs of the DUT's submodules."""

import dataclasses
import json
import re
import shutil

from . import slang, source
from .report import ERROR, FAILED, PROVEN, TIMEOUT, UNSUPPORTED
from .source import Property
from .util import run_cmd

# The flavors of property that a design may state, as the runner gives them a meaning.
FLAVORS = ('assert', 'assume')


class ElaborationError(Exception):
    """The sources could not be elaborated: `status` is ERROR, or TIMEOUT."""

    def __init__(self, message, status=ERROR):
        super().__init__(message)
        self.status = status


@dataclasses.dataclass
class Side:
    """The DUT or the spec."""
    ports: dict       # {name: (direction, width)}; for free parameters, the width is the
                      # declared type, with the localparams it reads expanded
    state: list       # types of the cells that hold state
    properties: list  # Property of every property inside it


@dataclasses.dataclass
class Design:
    """The designs of a configuration."""
    dut: Side       # with the specs of its submodules bound
    spec: Side      # with the same bind statements
    packages: list  # names of the packages of the sources
    binds: str      # path of the bind statements
    evidence: str   # log of the elaboration
    decls: dict = dataclasses.field(default_factory=dict)  # {module: source.Module} of the
                                                           # DUT and the spec

    @property
    def ports(self):
        """The ports of the DUT, {name: (direction, width)}."""
        return self.dut.ports


def submodules(job):
    """The modules instantiated inside the DUT of `job`, at any depth, in its configuration:
    sorted, each once."""
    [top] = read(job, [job.scope['dut']], job.cfg).instances
    return sorted({inst.definition for inst in top.descendants()})


def read(job, tops, cfg, files=()):
    """The slang.Ast of the modules `tops`, elaborated with the parameter values `cfg` from
    the file list of `job` and the extra source `files`."""
    script = '{}; {}'.format(slang.PLUGIN, slang.read_ast(job.scope['flist'], cfg, tops, files))
    rc, out = run_cmd(job.yosys + ['-q', '-p', script], job.workdir, job.timeout)
    if rc is None:
        raise ElaborationError('slang timed out reading the AST of {}'.format(
            ', '.join(tops)), TIMEOUT)
    try:
        if rc != 0:
            raise ValueError(out.strip()[-2000:])
        ast = slang.parse_ast(out)
    except (ValueError, KeyError) as e:
        raise ElaborationError('no AST of {}: {}'.format(', '.join(tops), e))
    found = sorted(i.definition for i in ast.instances)
    if found != sorted(tops):
        raise ElaborationError('the AST has the top modules {}, not {}'.format(
            found, sorted(tops)))
    return ast


def elaborate(job, binds):
    """The Design of `job`: the DUT and the spec, read with the bind statements `binds` (a
    path)."""
    dut, spec = job.scope['dut'], job.scope['spec']
    dut_ast = read(job, [dut], job.cfg, [binds])
    spec_ast = read(job, [spec], job.cfg, [binds])
    wd = job.workdir / 'frontend'
    # Results of an earlier run must not be read as those of this one.
    shutil.rmtree(str(wd), ignore_errors=True)
    wd.mkdir(parents=True)
    # The netlists leave the properties out: slang reads all of SystemVerilog, but builds
    # netlists of some properties only.
    (wd / 'netlists.ys').write_text('\n'.join([
        slang.PLUGIN,
        slang.read_slang(job.scope['flist'], job.cfg, dut, [binds], '--ignore-assertions'),
        'proc', 'write_json dut.json', 'design -reset',
        slang.read_slang(job.scope['flist'], job.cfg, spec, [binds], '--ignore-assertions'),
        'proc', 'write_json spec.json', '']))
    rc, out = run_cmd(job.yosys + ['-q', '-l', 'netlists.log', 'netlists.ys'], wd, job.timeout)
    if rc is None:
        raise ElaborationError('slang timed out', TIMEOUT)
    try:
        if rc != 0:
            raise ValueError(out.strip()[-2000:])
        nets = {top: slang.read_netlist(wd / (role + '.json'), top)
                for role, top in (('dut', dut), ('spec', spec))}
    except (OSError, ValueError, KeyError) as e:
        raise ElaborationError(str(e))

    def side(top, ast):
        [inst] = ast.instances
        props = [Property(p.flavor, p.concurrent, p.procedure)
                 for i in [inst] + list(inst.descendants()) for p in i.properties]
        return Side(nets[top].ports, nets[top].state, props)

    return Design(side(dut, dut_ast), side(spec, spec_ast),
                  sorted(set(dut_ast.packages) | set(spec_ast.packages)), str(binds),
                  str(wd / 'netlists.log'), declarations(job))


def read_sources(flist):
    """(modules, packages) declared in the sources of the command file `flist`
    (`source.read`). Raises ElaborationError if they cannot be read."""
    try:
        return source.read(flist)
    except source.SourceError as e:
        raise ElaborationError('cannot read the declarations: {}'.format(e))


def _sources(job):
    return job.sources() if job.sources else read_sources(job.scope['flist'])


def declarations(job, modules=None):
    """{module: source.Module} of the DUT and the spec of `job`, as declared in its sources."""
    if modules is None:
        modules, _ = _sources(job)
    out = {}
    for name in (job.scope['dut'], job.scope['spec']):
        if name not in modules:
            raise ElaborationError('module {} is not declared in the sources'.format(name))
        if modules[name].error:
            raise ElaborationError(modules[name].error, UNSUPPORTED)
        out[name] = modules[name]
    return out


def _inside(modules, name, seen):
    """The modules instantiated inside `name`, at any depth, as declared in `modules`."""
    for sub in modules[name].instances:
        if sub not in modules:
            raise ElaborationError('{} instantiates {}, which is not declared in the '
                                   'sources'.format(name, sub))
        if sub not in seen:
            seen.add(sub)
            _inside(modules, sub, seen)
    return seen


def declared_submodules(job):
    """The modules instantiated inside the DUT of `job`, at any depth, in every generate
    branch, as declared in its sources: the counterpart of `submodules` for free
    parameters."""
    modules, _ = _sources(job)
    return sorted(_inside(modules, job.scope['dut'], set()))


def declare(job, binds):
    """The Design of a job with free parameters, read with the bind statements `binds` (a
    path) from the declarations in the sources, without elaborating anything. The width of a
    port is its declared type, with the localparams it reads expanded; the properties are
    every property statement in the syntax of the DUT and of the modules it instantiates, in
    every generate branch."""
    modules, packages = _sources(job)
    decls = declarations(job, modules)

    def side(name):
        m = modules[name]
        props = list(m.properties)
        for sub in sorted(_inside(modules, name, set())):
            props += modules[sub].properties
        ports = {p.name: (p.direction, expand(m, p.type)) for p in m.ports}
        return Side(ports, [], props)
    wd = job.workdir / 'frontend'
    shutil.rmtree(str(wd), ignore_errors=True)
    wd.mkdir(parents=True)
    evidence = wd / 'declarations.json'
    evidence.write_text(json.dumps({n: dataclasses.asdict(m) for n, m in decls.items()},
                                   indent=1, sort_keys=True) + '\n')
    return Design(side(job.scope['dut']), side(job.scope['spec']), packages, str(binds),
                  str(evidence), decls)


_NAME = re.compile(r'(?<![A-Za-z0-9_$:.])([A-Za-z_][A-Za-z0-9_$]*)(?![A-Za-z0-9_$]|\s*::)')


def expand(module, text, depth=0):
    """`text` with the localparams of `module` (source.Module) that it reads replaced by their
    definitions, so that two modules that declare the same public parameters give equal texts
    for equal types."""
    if depth > 20:
        raise ElaborationError('{}: localparams that refer to each other'.format(module.name))
    local = {p.name: p for p in module.params if not p.public}

    def sub(m):
        p = local.get(m.group(1))
        if p is None:
            return m.group(1)
        if p.kind == 'localtype':
            return expand(module, p.default, depth + 1)
        return '({})'.format(expand(module, p.default, depth + 1))
    return ' '.join(_NAME.sub(sub, text).split())


def inner_properties(job, design):
    """The properties that composition proves: all those inside the DUT, with its bound
    specs, but the assumptions of an RTL-as-spec DUT, which are its domain."""
    rtl = job.scope['spec_kind'] == 'rtl'
    return [p for p in design.dut.properties if not (rtl and p.flavor == 'assume')]


# The obligations decided on the design ---------------------------------------------------

def expected_spec_ports(dut_ports, kind):
    """The ports the spec must have: those of the DUT for an executable spec. For a property
    spec, every port of the DUT as an input: the proofs connect the outputs of the DUT to the
    spec, whose assertions check them."""
    if kind == 'executable':
        return dict(dut_ports)
    return {n: ('input', w) for n, (_, w) in dut_ports.items()}


# The suffix of the care mask of an output.
CARE = '_care'


def care_ports(dut_ports):
    """The care masks that a spec may have, {name: (direction, width)}: for each output `o`
    of the DUT, an output `o_care` as wide, unless the DUT has a port of that name."""
    return {n + CARE: ('output', w) for n, (d, w) in dut_ports.items()
            if d == 'output' and n + CARE not in dut_ports}


def cares(dut_ports, spec_ports, kind):
    """{output of the DUT: its care mask}, for the care masks that the spec has. An
    RTL-as-spec DUT has none: its outputs are its own."""
    if kind == 'rtl':
        return {}
    return {c[:-len(CARE)]: c for c in care_ports(dut_ports) if c in spec_ports}


def free_interface(design, kind):
    """`interface` for free parameters: the DUT and the spec declare the same public
    parameters, of the same types, and the ports the kind of spec requires, of the same
    declared types once their localparams are expanded. Types that differ as text may still
    be equal for every legal value of the parameters, which is not checked yet: UNSUPPORTED,
    not FAILED."""
    dut, spec = design.dut, design.spec
    ev = design.evidence
    decls = list(design.decls.values())
    params = [[(p.name, p.kind, p.type) for p in d.params if p.public] for d in decls]
    if params[0] != params[-1]:
        names = [[n for n, _, _ in ps] for ps in params]
        status = FAILED if names[0] != names[-1] else UNSUPPORTED
        return {'status': status, 'evidence': ev,
                'detail': 'the DUT and the spec declare different parameters: {} and {}'.format(
                    params[0], params[-1])}
    result = interface(design, kind)
    if result['status'] == PROVEN:
        result['detail'] += '; parameters {}, free'.format([n for n, _, _ in params[0]])
        return result
    # Names and directions alone: a mismatch there is a genuine one.
    expected = {n: d for n, (d, _) in expected_spec_ports(dut.ports, kind).items()}
    allowed = {n for n, (d, _) in care_ports(dut.ports).items()}
    got = {n: d for n, (d, _) in spec.ports.items()
           if n in expected or n not in allowed or d != 'output'}
    if got == expected:
        result['status'] = UNSUPPORTED
        result['detail'] = ('the spec has the required ports and directions, but some declared '
                            'types differ as text; their equality for every legal parameter '
                            'value is not checked yet: ' + result['detail'])
    return result


def interface(design, kind):
    """The ports of the spec, with their directions and widths, are exactly those that the
    particular kind of spec requires for this DUT (see `expected_spec_ports`), and care masks
    of its outputs (see `care_ports`)."""
    dut, spec, ev = design.dut, design.spec, design.evidence
    if kind == 'properties' and not any(d == 'output' for d, _ in dut.ports.values()):
        return {'status': FAILED, 'evidence': ev, 'detail': 'the DUT has no outputs'}
    expected = expected_spec_ports(dut.ports, kind)
    allowed = care_ports(dut.ports)
    masks = sorted(n for n in spec.ports if n not in expected and spec.ports[n] == allowed.get(n))
    got = {n: p for n, p in spec.ports.items() if n not in masks}
    if got == expected:
        ports = {n: '{} {}'.format(d, w) for n, (d, w) in sorted(dut.ports.items())}
        return {'status': PROVEN, 'evidence': ev, 'detail': 'ports {}{}'.format(
            ports, '; care masks {}'.format(masks) if masks else '')}
    diff = sorted(set(expected.items()) ^ set(got.items()))
    return {'status': FAILED, 'evidence': ev,
            'detail': 'spec ports {} differ from the {} ports {} required by DUT ports {}, '
                      'with care masks {} allowed; mismatching: {}'.format(
                          spec.ports, kind, expected, dut.ports, sorted(allowed), diff)}


def fragment(job, design):
    """The designs are in the fragment of the scope.

    Combinational: neither design has state, and their properties are immediate. Sequential:
    the clock and reset of the scope are 1-bit inputs of the DUT. Both: their only properties
    are assertions and assumptions, and none is concurrent in an `initial` block, which the
    reset rule gives no meaning."""
    combinational = job.scope['fragment'] == 'combinational'
    problems = []
    for who, side in (('DUT', design.dut), ('spec', design.spec)):
        props = side.properties
        if combinational and side.state:
            problems.append('{} has state {}'.format(who, sorted(set(side.state))))
        flavors = sorted({p.flavor for p in props} - set(FLAVORS))
        if flavors:
            problems.append('{} has properties of flavor {}'.format(who, flavors))
        if combinational and any(p.concurrent for p in props):
            problems.append('{} has clocked properties'.format(who))
        if any(p.concurrent and p.procedure == 'Initial' for p in props):
            problems.append('{} has concurrent properties in an initial block'.format(who))
    if not combinational:
        for port in (job.scope['clock'], job.scope['reset']['port']):
            if design.dut.ports.get(port) != ('input', 1):
                problems.append('{} is not a 1-bit input of the DUT'.format(port))
    ev = design.evidence
    if problems:
        return {'status': UNSUPPORTED, 'evidence': ev, 'detail': '; '.join(problems) + (
            ' (only stateless combinational designs, with immediate assertions and '
            'assumptions, are supported)' if combinational else '')}
    if combinational:
        return {'status': PROVEN, 'evidence': ev,
                'detail': 'no state in DUT or spec, and only immediate assertions and '
                          'assumptions'}
    return {'status': PROVEN, 'evidence': ev,
            'detail': 'one clock ({}) and reset ({}), and only assertions and assumptions'
                      .format(job.scope['clock'], job.scope['reset']['port'])}
