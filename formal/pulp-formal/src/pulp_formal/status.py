# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""The verification status of every IP of a package, from the reports of an earlier `prove`.

The IPs are the modules of the package's sources, each in the file named after it,
`<module>.sv`, as for specs. An IP has a spec if the manifest lists it. Nothing is proven
here: the claims and statuses are those of the reports, as they were written.

The size of a separate spec, `<spec>.sv` next to the scope, is compared with that of the
RTL, `<dut>.sv` in the sources, in lines of code. Only these two files are counted, not the
modules they instantiate.
"""

import json
import re
from pathlib import Path

from . import slang
from .gate import OBLIGATIONS
from .backends import FREE
from .report import (ERROR, FAILED, MISSING, PARTIALLY_VERIFIED, PROVEN, RTL_AS_SPEC,
                     RTL_AS_SPEC_FOR_DECLARED_CONFIGURATIONS, TIMEOUT, UNKNOWN, UNSUPPORTED,
                     UNVERIFIED, VERIFIED, VERIFIED_FOR_DECLARED_CONFIGURATIONS)
from .scope import ScopeError, parse_scope

# Files of the sources that hold no IP.
NOT_IPS = ('_pkg', '_intf')

# The state of an IP: the claim of its report, or why it has none.
NO_SPEC = 'no spec'
NO_REPORT = 'no report'
# Without a qualifier, the claim holds for every legal value of the parameters (the `sv2lean`
# backend).
STATES = {
    VERIFIED: 'verified',
    VERIFIED_FOR_DECLARED_CONFIGURATIONS: 'verified for declared configurations',
    RTL_AS_SPEC: 'rtl as spec',
    RTL_AS_SPEC_FOR_DECLARED_CONFIGURATIONS: 'rtl as spec for declared configurations',
    PARTIALLY_VERIFIED: 'partial',
    UNVERIFIED: 'unverified'
}
VERIFIED_STATES = (STATES[VERIFIED], STATES[VERIFIED_FOR_DECLARED_CONFIGURATIONS])
STATE_ORDER = tuple(STATES.values()) + (NO_REPORT, NO_SPEC)

# Every obligation, in gate order: a predicate spec has them all.
COLUMNS = OBLIGATIONS['predicate']
# Not-proven statuses, the worst first. A status not listed here is worse than all of them.
SEVERITY = (FAILED, ERROR, TIMEOUT, UNKNOWN, UNSUPPORTED, MISSING)
# A cell of an obligation that does not apply.
NONE = '-'
# The kind of spec of an IP whose scope cannot be read.
UNKNOWN_KIND = 'unknown'


def ips(stems, duts):
    """The IPs: the modules of the source files named `stems`, and the DUTs `duts`."""
    return sorted({s for s in stems if not s.endswith(NOT_IPS)} | set(duts))


def code_lines(path):
    """The lines of the HDL file `path` that are neither blank nor only comments."""
    text = re.sub(r'/\*.*?\*/', '', Path(path).read_text(), flags=re.S)
    return sum(1 for line in text.splitlines() if line.split('//')[0].strip())


def spec_sizes(manifest, reports, sources):
    """The lines of code of the spec and of the RTL, by DUT, of the DUTs of `manifest` with a
    separate spec whose files are found. `sources` maps file stems to the source files."""
    sizes = {}
    for entry in manifest:
        report = reports[entry['dut']]
        if not report or 'spec' not in report or report['spec']['kind'] == 'rtl':
            continue
        spec = Path(entry['scope']).parent / (report['spec']['module'] + '.sv')
        rtl = sources.get(entry['dut'])
        if spec.is_file() and rtl:
            sizes[entry['dut']] = (code_lines(spec), code_lines(rtl))
    return sizes


def spec_kind(path):
    """The kind of spec of the scope file `path`, or None if it cannot be read."""
    try:
        return parse_scope(Path(path).read_text())['spec_kind']
    except (OSError, ScopeError):
        return None


def read_report(builddir, dut):
    """The report that `prove` wrote for `dut` in `builddir`, or None if there is none that
    can be read."""
    try:
        return json.loads((Path(builddir) / dut / 'report.json').read_text())
    except (OSError, ValueError):
        return None


def cell(obligations):
    """The status of one obligation over all configurations: PROVEN, or its worst other
    status, with the number of configurations that have it."""
    statuses = [o['status'] for o in obligations]
    if not statuses:
        return MISSING
    worst = min((s for s in statuses if s != PROVEN), default=PROVEN,
                key=lambda s: SEVERITY.index(s) if s in SEVERITY else -1)
    return '{} {}/{}'.format(worst, statuses.count(worst), len(statuses))


def row(ip, has_spec, kind, report):
    """The row of `ip`: its name, state, spec kind, the cell of every column and the wall
    time of its run. `kind` is that of its scope, None if unknown."""
    return _row(ip, has_spec, kind, report) + [wall_time(report)]


def wall_time(report):
    """The wall time of the run of `report`, NONE without one."""
    if not report or 'wall_time' not in report:
        return NONE
    return '{:.1f}s'.format(report['wall_time'])


def _row(ip, has_spec, kind, report):
    if not has_spec:
        return [ip, NO_SPEC, NONE] + [NONE] * len(COLUMNS)
    if report is None:
        return [ip, NO_REPORT, kind or NONE] + [NONE] * len(COLUMNS)
    state = STATES.get(report['claim'], report['claim'])
    # Without a spec in the report, its scope was invalid and no obligation was run.
    if 'spec' not in report or kind is None:
        return [ip, state, kind or NONE] + [NONE] * len(COLUMNS)
    return [ip, state, kind] + [
        cell([o for o in report['obligations'] if o.get('obligation') == ob])
        if ob in OBLIGATIONS[kind] else NONE for ob in COLUMNS]


def status(manifest, flist, builddir):
    """The status of every IP: as text, a summary then one row per IP, and its `metrics`.
    `manifest` holds the entries of the manifest."""
    duts = [e['dut'] for e in manifest]
    reports = {dut: read_report(builddir, dut) for dut in duts}
    kinds = {e['dut']: spec_kind(e['scope']) for e in manifest}
    sources = {path.stem: path for path in slang.sources(flist)}
    rows = [row(ip, ip in reports, kinds.get(ip), reports.get(ip))
            for ip in ips(sources, duts)]
    sizes = spec_sizes(manifest, reports, sources)
    return render(sorted(rows, key=order), reports, sizes), metrics(rows, sizes)


def metrics(rows, sizes):
    """The global metrics of the rows: the number of IPs, of verified IPs, and of IPs with a
    spec by kind, in gate order, and the `sizes` of the specs (see `spec_sizes`). An IP whose
    kind is unknown (its scope cannot be read) is counted as UNKNOWN_KIND."""
    kinds = {}
    for r in rows:
        if r[1] != NO_SPEC:
            kind = r[2] if r[2] != NONE else UNKNOWN_KIND
            kinds[kind] = kinds.get(kind, 0) + 1
    order = list(OBLIGATIONS) + [UNKNOWN_KIND]
    return {'ips': len(rows),
            'verified': sum(r[1] in VERIFIED_STATES for r in rows),
            'kinds': {k: kinds[k] for k in order if k in kinds},
            'sizes': sizes}


def order(row):
    """The sort key of a row: by kind of spec, in gate order, then by IP. An IP with a spec
    of unknown kind (its scope cannot be read) comes after these, and one without a
    spec last."""
    kinds = list(OBLIGATIONS)
    if row[1] == NO_SPEC:
        rank = len(kinds) + 1
    else:
        rank = kinds.index(row[2]) if row[2] in kinds else len(kinds)
    return rank, row[0]


def render(rows, reports, sizes):
    counts = {}
    for r in rows:
        counts[r[1]] = counts.get(r[1], 0) + 1
    order = list(STATE_ORDER) + sorted(set(counts) - set(STATE_ORDER))
    # Only the reports of concrete bindings prove configurations; a free one has no grid.
    domains = [r['domain'] for r in reports.values()
               if r and 'domain' in r and r['domain'].get('binding') != FREE]
    lines = [
        '{} of {} IPs have a spec: {}'.format(
            len(reports), len(rows),
            ', '.join('{} {}'.format(counts[s], s) for s in order if s in counts)),
        'configurations proven: {} of {} declared'.format(
            sum(len(d['proven_configurations']) for d in domains),
            sum(d['declared_configurations'] for d in domains)),
    ]
    if sizes:
        spec, rtl = (sum(s[i] for s in sizes.values()) for i in (0, 1))
        lines.append('spec size: {} lines for {} lines of RTL ({:.2f}x), over {} IPs with a '
                     'separate spec'.format(spec, rtl, spec / rtl if rtl else 0, len(sizes)))
    lines.append('')
    table = [['IP', 'state', 'spec'] + list(COLUMNS) + ['time']] + rows
    widths = [max(len(r[i]) for r in table) for i in range(len(table[0]))]
    lines += ['  '.join(c.ljust(w) for c, w in zip(r, widths)).rstrip() for r in table]
    return '\n'.join(lines) + '\n'
