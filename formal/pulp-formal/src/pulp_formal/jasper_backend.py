# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""The `jasper` backend: Cadence Jasper proves the models (`models.py`), for combinational and
sequential designs.

One session per configuration runs every model: first those read without the bind
statements, then, after reading the sources again with them, the others. A role is a Tcl
procedure on the properties of its instance (`PROCS`). Each model must have as many targets as
the frontend found properties for it: Jasper ignores `initial` and `final` blocks, and must
have read every other property.

A session runs a Tcl script in batch mode. The script writes its results, one per line with
tab-separated fields, to `results.txt` in the directory of the session, never to the log, so
that log messages cannot be read as results.
"""

import dataclasses
import shutil
from pathlib import Path

from . import slang
from .backend import Backend
from .models import DEPENDENT, clocking
from .report import ERROR, FAILED, PROVEN, TIMEOUT, UNKNOWN
from .util import run_cmd, tool_version


class JasperBackend(Backend):
    name = 'jasper'
    fragments = ('combinational', 'sequential')

    def versions(self, tools):
        return {'jasper': tool_version(tools['jasper'], '-version')}

    def prove(self, job, design, checks, proofs):
        models = checks + proofs
        flist = job.workdir / 'jasper.f'
        try:
            file_list(flist, slang.flist_entries(job.scope['flist']))
        except slang.FileListError as e:
            return {m.name: {'status': ERROR, 'evidence': None, 'detail': str(e)}
                    for m in models}
        tops = job.workdir / 'pf_models.sv'
        tops.write_text('\n'.join(m.top for m in models))
        body = []
        for binds in (False, True):
            group = [m for m in models if m.binds == binds]
            if not group:
                continue
            if body:
                body += ['clear -all', 'set_elaborate_single_run_mode off',
                         'set_prove_time_limit {}s'.format(job.timeout)]
            body.append('analyze -sv12 -f {} {} {}'.format(
                flist, design.binds if binds else '', tops))
            body += [_tcl(job, m) for m in group]
        session = run(job, 'jasper_prove', '\n'.join(body),
                      job.timeout * (len(models) + 1) + 300)
        res = {}
        for m in models:
            res[m.name] = _dependence(session, m) or verdict(
                session, m.name, m.cover, m.proven, m.failed,
                expected=sum(1 for p in m.targets
                             if p.procedure not in ('Initial', 'Final')),
                strip=m.strip)
        return res


def _tcl(job, model):
    """The Tcl block that elaborates `model`, sets up its clock and reset, applies its roles,
    and proves its targets."""
    clocks = clocking(job)
    lines = ['elaborate -top pf_' + model.name,
             "pf_sequential {} {} 1'b{}".format(*clocks) if clocks else 'pf_combinational']
    if model.independent:
        inst, prefix = model.independent
        lines += ['foreach a [pf_props assume {} own] {{'.format(inst),
                  '  foreach s [get_fanin $a -transitive] {',
                  '    if {{[string match {}* $s]}} {{ pf_emit dependence {} $a $s }}'.format(
                      prefix, model.name),
                  '  }',
                  '}']
    for r in model.roles:
        props = '[pf_props {} "{}" {}]'.format(r.flavor, r.instance, r.which)
        if r.action == 'remove':
            lines.append('pf_remove {} {}'.format(r.flavor, props))
        else:
            lines.append('pf_{} {}'.format(r.action, props))
    lines.append('pf_prove {} {}'.format(
        model.name, '[pf_list cover]' if model.cover else '[pf_props assert "" all]'))
    return 'pf_model {} {{\n{}\n}}\n'.format(model.name, '\n'.join('  ' + l for l in lines))


def _dependence(session, model):
    """FAILED if an assumption of `model` reads a signal it must not (`independent`)."""
    deps = sorted({rec[2] for rec in session.records
                   if rec[0] == 'dependence' and rec[1] == model.name})
    if deps:
        return {'status': FAILED, 'evidence': session.log,
                'detail': '{} ({})'.format(DEPENDENT, ', '.join(map(short_name, deps)))}
    return None


# How Jasper reports a property, and the status it gives the runner. Only `proven` proves an
# assertion, and only `covered` reaches a cover: bounded proofs, abstraction counterexamples
# (`ar_cex`), properties marked proven by a user, and anything undecided are UNKNOWN.
ASSERT_STATUS = {'proven': PROVEN, 'cex': FAILED}
COVER_STATUS = {'covered': PROVEN, 'unreachable': FAILED}

# Defined while reading the sources, as the slang frontend defines it: both backends, and
# slang's AST, then read the same code.
DEFINES = ('SYNTHESIS',)

# The results file of a session.
RESULTS = 'results.txt'

# Tcl procedures shared by all scripts. Property names are given without the task prefix
# (`<embedded>::`), relative to nothing: `<top>.<path>.<label>`.
PROCS = r'''
set pf_out [open results.txt w]
proc pf_emit {args} { global pf_out; puts $pf_out [join $args "\t"]; flush $pf_out }
proc pf_name {p} { regsub {^.*::} $p {} }

# The enabled properties of `type` (assert, assume or cover) stated in the design, or
# converted from one, not those that Jasper adds itself (e.g. `:precondition1`).
proc pf_list {type} {
  set r {}
  foreach p [get_property_list -include [list type $type] -exclude {disabled 1}] {
    set n [pf_name $p]
    if {[regexp {^[^:]+(:assert|:assume)?$} $n]} { lappend r $n }
  }
  return $r
}

# The instance, as a path relative to the top, that states the property `name`: the longest
# instance path that its scope starts with, or "" for the top itself.
proc pf_owner {name} {
  set rel [join [lrange [split [lindex [split $name :] 0] .] 1 end] .]
  set best ""
  foreach inst [lrange [get_design_info -list instance -silent] 1 end] {
    if {[string first "$inst." $rel] == 0 && [string length $inst] > [string length $best]} {
      set best $inst
    }
  }
  return $best
}

# The properties of `type` inside the instance `inst` (a path relative to the top, or "" for
# the whole design): `own` those that `inst` states itself, `inner` those of the instances
# inside it, `all` both.
proc pf_props {type inst which} {
  set r {}
  foreach n [pf_list $type] {
    set rel [join [lrange [split [lindex [split $n :] 0] .] 1 end] .]
    if {$inst ne "" && [string first "$inst." $rel] != 0} { continue }
    set own [expr {[pf_owner $n] eq $inst}]
    if {$which eq "all" || ($which eq "own") == $own} { lappend r $n }
  }
  return $r
}

proc pf_to_assert {names} {
  if {[llength $names]} { assert -from_assume {*}$names -remove_original }
}
proc pf_to_assume {names} {
  if {[llength $names]} { assume -from_assert {*}$names -remove_original }
}
# Properties stated in the sources cannot be removed, only disabled: a disabled assumption
# constrains nothing, and a disabled assertion is not proven.
proc pf_remove {type names} { if {[llength $names]} { $type -disable {*}$names } }

# Every register starts with an arbitrary value: no reset analysis, and no initial values.
# Reset is asserted in cycle 0 only, and free from cycle 1.
proc pf_sequential {clk rst asserted} {
  clock $clk
  reset -init_state $::pf_empty_init
  assume -bound 1 -name pf_reset_in_cycle_0 "$rst == $asserted"
}
proc pf_combinational {} { clock -none; reset -none }

# Prove `targets`, and emit the status of each, and the trace of each counterexample.
proc pf_prove {model targets} {
  pf_emit targets $model [llength $targets]
  if {[llength $targets]} { prove -property $targets }
  set n 0
  foreach t $targets {
    set st [get_status $t]
    pf_emit status $model $t $st
    if {$st eq "cex"} {
      set vcd [file join [pwd] "cex_${model}_[incr n].vcd"]
      if {![catch {visualize -violation -property $t -batch; visualize -save -vcd $vcd -force}]} {
        pf_emit trace $model $t $vcd
      }
    }
  }
}

# Run the model `body`; any Tcl error is the model's result.
proc pf_model {model body} {
  pf_emit begin $model
  if {[catch {uplevel 1 $body} msg]} { pf_emit error $model [string map {"\n" " "} $msg] }
  pf_emit end $model
}
'''


@dataclasses.dataclass
class Session:
    """The outcome of a Jasper run."""
    rc: object      # return code, or None on timeout
    log: str        # path of the log
    records: list   # results, each a list of fields
    output: str     # what Jasper printed


def file_list(flist_path, entries, extra=()):
    """Write a Jasper file list to `flist_path`: the `entries` of the slang command file
    (`slang.flist_entries`), with absolute paths, the defines of the frontend, and the extra
    files `extra`."""
    lines = ['+define+' + d for d in DEFINES]
    for kind, value in entries:
        lines.append({'incdir': '+incdir+{}', 'define': '+define+{}',
                      'file': '{}'}[kind].format(value))
    lines += [str(f) for f in extra]
    Path(flist_path).write_text('\n'.join(lines) + '\n')


def run(job, name, body, timeout):
    """Run the Tcl `body`, after the shared procedures, in <workdir>/<name>."""
    wd = job.workdir / name
    # Results of an earlier run must not be read as those of this one.
    shutil.rmtree(str(wd), ignore_errors=True)
    wd.mkdir(parents=True)
    (wd / 'empty.init').write_text('')
    script = '\n'.join(['set pf_empty_init {}'.format(wd / 'empty.init'),
                        'set_elaborate_single_run_mode off',
                        'set_prove_time_limit {}s'.format(job.timeout),
                        PROCS, body, 'exit -force', ''])
    (wd / (name + '.tcl')).write_text(script)
    rc, out = run_cmd(job.jasper + ['-batch', '-tcl', name + '.tcl'], wd, timeout)
    log = wd / (name + '.log')
    log.write_text(out)
    results = wd / RESULTS
    records = ([line.split('\t') for line in results.read_text().splitlines()]
               if results.exists() else [])
    return Session(rc, str(log), records, out)


def model_results(session):
    """{model: {statuses, error, targets, ended, traces}} of the models run in `session`: the
    Jasper status of each target property, the error that stopped the model, if any, the
    number of targets it reported, whether it ran to its end, and the trace of each
    counterexample."""
    found = {}
    for rec in session.records:
        kind, model = rec[0], rec[1] if len(rec) > 1 else None
        if kind == 'begin':
            found[model] = {'statuses': {}, 'error': None, 'targets': None, 'ended': False,
                            'traces': {}}
        elif kind == 'trace':
            found[model]['traces'][rec[2]] = rec[3]
        elif kind == 'targets':
            found[model]['targets'] = int(rec[2])
        elif kind == 'status':
            found[model]['statuses'][rec[2]] = rec[3]
        elif kind == 'error':
            found[model]['error'] = rec[2] if len(rec) > 2 else 'unknown error'
        elif kind == 'end':
            found[model]['ended'] = True
    return found


def verdict(session, model, cover=False, proven='', failed='', expected=None, strip=''):
    """The result of `model` in `session`: PROVEN, with the detail `proven`, if every target
    is proven (or, with `cover`, covered); FAILED, with `failed` and the failing targets, if
    any is refuted; UNKNOWN if any is undecided; TIMEOUT or ERROR if the session or the model
    did not finish. With `expected`, the model must have that many targets. Property names
    in the detail lose the prefix `strip`."""
    ev = session.log
    if session.rc is None:
        return {'status': TIMEOUT, 'detail': 'jasper timed out', 'evidence': ev}
    res = model_results(session).get(model)
    if res is None or not res['ended'] or res['targets'] is None:
        if res and res['error']:
            return {'status': ERROR, 'evidence': ev,
                    'detail': 'model {} failed: {}'.format(model, res['error'])}
        return {'status': ERROR, 'evidence': ev,
                'detail': 'model {} did not run: {}'.format(model, session.output.strip()[-2000:])}
    if res['error']:
        return {'status': ERROR, 'evidence': ev,
                'detail': 'model {} failed: {}'.format(model, res['error'])}
    if expected is not None and res['targets'] != expected:
        return {'status': ERROR, 'evidence': ev,
                'detail': 'model {} has {} properties to prove, not {}'.format(
                    model, res['targets'], expected)}
    if len(res['statuses']) != res['targets']:
        return {'status': ERROR, 'evidence': ev,
                'detail': 'model {}: {} of {} results'.format(
                    model, len(res['statuses']), res['targets'])}
    table = COVER_STATUS if cover else ASSERT_STATUS
    mapped = {name: table.get(st, UNKNOWN) for name, st in res['statuses'].items()}
    refuted = sorted(n for n, s in mapped.items() if s == FAILED)
    if refuted:
        # The trace of a counterexample, if Jasper saved one.
        traces = [res['traces'][n] for n in refuted if n in res['traces']]
        return {'status': FAILED, 'evidence': traces[0] if traces else ev,
                'detail': '{} (failed: {})'.format(failed, ', '.join(
                    short_name(n, strip) for n in refuted))}
    undecided = sorted('{} {}'.format(short_name(n, strip), res['statuses'][n])
                       for n, s in mapped.items() if s != PROVEN)
    if undecided:
        return {'status': UNKNOWN, 'evidence': ev,
                'detail': 'not decided: {}'.format(', '.join(undecided))}
    return {'status': PROVEN, 'detail': proven, 'evidence': ev}


def short_name(name, strip=''):
    """A property name without the top module of its model, the prefix `strip`, or the
    suffix of a converted property, e.g. `i_dut.i_child.legal_sel`."""
    name = name.split('.', 1)[-1].split(':')[0]
    return name[len(strip):] if strip and name.startswith(strip) else name
