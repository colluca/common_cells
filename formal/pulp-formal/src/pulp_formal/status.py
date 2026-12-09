# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""The verification status of every IP of a package, from the reports of an earlier `prove`.

The IPs are the modules of the package's sources, each in the file named after it,
`<module>.sv`, as for specs. An IP has a spec if the manifest lists it. Nothing is proven
here: the claims and statuses are those of the reports, as they were written.
"""

import json
from pathlib import Path

from . import bind
from .gate import OBLIGATIONS
from .report import (ERROR, FAILED, MISSING, PARTIAL, PROVEN, RTL_AS_SPEC, TIMEOUT, UNKNOWN,
                     UNSUPPORTED, UNVERIFIED, VERIFIED)

# Files of the sources that hold no IP.
NOT_IPS = ('_pkg', '_intf')

# The state of an IP: the claim of its report, or why it has none.
NO_SPEC = 'no spec'
NO_REPORT = 'no report'
STATES = {VERIFIED: 'verified', RTL_AS_SPEC: 'rtl as spec', PARTIAL: 'partial',
          UNVERIFIED: 'unverified'}
STATE_ORDER = tuple(STATES.values()) + (NO_REPORT, NO_SPEC)

# Every obligation, in gate order: a property spec has them all.
COLUMNS = OBLIGATIONS['properties']
# Not-proven statuses, the worst first. A status not listed here is worse than all of them.
SEVERITY = (FAILED, ERROR, TIMEOUT, UNKNOWN, UNSUPPORTED, MISSING)
# A cell of an obligation that does not apply.
NONE = '-'


def ips(flist, duts):
    """The IPs: the modules of the sources that the slang command file `flist` lists, and
    the DUTs `duts`."""
    stems = {path.stem for path in bind.sources(flist)}
    return sorted({s for s in stems if not s.endswith(NOT_IPS)} | set(duts))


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


def row(ip, has_spec, report):
    """The row of `ip`: its name, state, spec kind and the cell of every column."""
    if not has_spec:
        return [ip, NO_SPEC, NONE] + [NONE] * len(COLUMNS)
    if report is None:
        return [ip, NO_REPORT, NONE] + [NONE] * len(COLUMNS)
    state = STATES.get(report['claim'], report['claim'])
    # Without a spec, the scope was invalid and no obligation was run.
    if 'spec' not in report:
        return [ip, state, NONE] + [NONE] * len(COLUMNS)
    kind = report['spec']['kind']
    return [ip, state, kind] + [
        cell([o for o in report['obligations'] if o.get('obligation') == ob])
        if ob in OBLIGATIONS[kind] else NONE for ob in COLUMNS]


def status(manifest, flist, builddir):
    """The status of every IP, as text: a summary, then one row per IP. `manifest` holds the
    entries of the manifest."""
    duts = [e['dut'] for e in manifest]
    reports = {dut: read_report(builddir, dut) for dut in duts}
    rows = [row(ip, ip in reports, reports.get(ip)) for ip in ips(flist, duts)]
    return render(sorted(rows, key=order), reports)


def order(row):
    """The sort key of a row: by kind of spec, in gate order, then by IP. An IP with a spec
    of unknown kind (no report, or an invalid scope) comes after these, and one without a
    spec last."""
    kinds = list(OBLIGATIONS)
    if row[1] == NO_SPEC:
        rank = len(kinds) + 1
    else:
        rank = kinds.index(row[2]) if row[2] in kinds else len(kinds)
    return rank, row[0]


def render(rows, reports):
    counts = {}
    for r in rows:
        counts[r[1]] = counts.get(r[1], 0) + 1
    order = list(STATE_ORDER) + sorted(set(counts) - set(STATE_ORDER))
    domains = [r['domain'] for r in reports.values() if r and 'domain' in r]
    lines = [
        '{} of {} IPs have a spec: {}'.format(
            len(reports), len(rows),
            ', '.join('{} {}'.format(counts[s], s) for s in order if s in counts)),
        'configurations proven: {} of {} declared'.format(
            sum(len(d['proven_configurations']) for d in domains),
            sum(d['declared_configurations'] for d in domains)),
        '',
    ]
    table = [['IP', 'state', 'spec'] + list(COLUMNS)] + rows
    widths = [max(len(r[i]) for r in table) for i in range(len(table[0]))]
    lines += ['  '.join(c.ljust(w) for c, w in zip(r, widths)).rstrip() for r in table]
    return '\n'.join(lines) + '\n'
