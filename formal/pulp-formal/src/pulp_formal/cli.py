# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""Command-line interface."""

import argparse
import os
import shlex
import sys
from pathlib import Path

import yaml

from . import backends
from .bind import BindError
from .slang import FileListError
from .gate import run_obligations
from .manifest import ManifestError, load_manifest
from .report import ACCEPTED, Report
from .review import FORMATS, ReviewError
from .review import review as run_review
from .scope import ScopeError, load_scope
from .status import status as render_status
from .util import tool_version


def tool_versions(args):
    """The backend, and the versions of its tools. The slang frontend runs in Yosys for every
    backend that uses concrete parameters."""
    backend = backends.get(args.backend)
    versions = backend.versions(**_job_options(args))
    if backend.binding != backends.FREE:
        versions.setdefault('yosys', tool_version(args.yosys, '-V'))
    return dict(versions, backend=args.backend)


def _job_options(args):
    """The keyword arguments of a `gate.Job`."""
    return {'yosys': args.yosys, 'sby': args.sby, 'jasper': args.jasper,
            'sv2lean': args.sv2lean, 'lake': args.lake, 'proof_dir': args.lean_proofs,
            'timeout': args.timeout, 'backend': args.backend, 'action': args.action}


def targets(args):
    """The (dut, scope, spec) of each IP to run on: those of the manifest, or the single one
    on the command line."""
    if args.manifest is None:
        if args.dut is None or args.scope is None:
            raise SystemExit('pulp-formal {}: give a DUT and --scope, or --manifest'.format(
                args.cmd))
        return [(args.dut, args.scope, args.spec)]
    if args.dut is not None or args.scope is not None or args.spec is not None:
        raise SystemExit('pulp-formal {}: --manifest names the IPs, their scopes and specs, '
                         'so no DUT, --scope or --spec can be given'.format(args.cmd))
    try:
        return [(e['dut'], e['scope'], e['spec']) for e in load_manifest(args.manifest)]
    except ManifestError as e:
        raise SystemExit('pulp-formal {}: {}'.format(args.cmd, e))


def prove(args):
    ips = targets(args)
    versions = tool_versions(args)
    rcs = [(dut, prove_one(args, dut, scope, spec, versions)) for dut, scope, spec in ips]
    failed = [dut for dut, rc in rcs if rc]
    skipped = [dut for dut, rc in rcs if rc is None]
    if len(ips) > 1:
        print('{} of {} IPs accepted{}{}'.format(
            len(ips) - len(failed) - len(skipped), len(ips),
            '; skipped: ' + ', '.join(skipped) if skipped else '',
            '; not accepted: ' + ', '.join(failed) if failed else ''))
    return 1 if failed else 0


def prove_one(args, dut, scope_path, spec, versions):
    """0 if the IP is accepted, 1 if not, None if the backend does not check its fragment."""
    report = Report(versions, dut)
    try:
        scope = load_scope(scope_path, args.flist, dut, spec)
    except (OSError, yaml.YAMLError, ScopeError) as e:
        report.set_scope(None, error=str(e))
        return finish(report, Path(args.builddir).resolve() / dut / 'report.json')

    # Skipped with no report, so that the report of another backend stays.
    if scope['fragment'] not in backends.get(args.backend).fragments:
        print('{}: skipped: the {} backend does not check {} IPs'.format(
            dut, args.backend, scope['fragment']))
        return None

    report.set_scope(scope)
    builddir = Path(args.builddir).resolve() / scope['dut']
    report.binding = backends.get(args.backend).binding
    obligations, report.coverage = run_obligations(scope, builddir, args.jobs,
                                                   **_job_options(args))
    report.add(obligations)
    if args.action == 'prepare':
        return prepared(report, builddir / 'prepare_report.json')
    else:
        return finish(report, builddir / 'report.json')


def prepared(report, path):
    report.write(path)
    report.print_preparation(path)
    # `prepare` proves nothing: success when the propositions are built.
    return 0 if report.prepared else 1


def finish(report, path):
    report.write(path)
    report.print_summary(path)
    # Success only with every obligation proven.
    return 0 if report.claim in ACCEPTED else 1


def review(args):
    for dut, scope, spec in targets(args):
        try:
            result = run_review(dut, scope, args.base, args.head, spec)
        except ReviewError as e:
            raise SystemExit('pulp-formal review: {}: {}'.format(dut, e))
        sys.stdout.write(FORMATS[args.format](result))
    # Findings are warnings: the changes are reviewed in their pull request.
    return 0


def status(args):
    try:
        text, metrics = render_status(load_manifest(args.manifest), args.flist, args.builddir)
    except (ManifestError, BindError, FileListError) as e:
        raise SystemExit('pulp-formal status: {}'.format(e))
    sys.stdout.write(text)
    if args.plot:
        try:
            from .plot import plot
            plot(metrics, args.plot)
        except ImportError as e:
            raise SystemExit("pulp-formal status: --plot needs matplotlib: "
                             "pip install 'pulp-formal[plot]' ({})".format(e))
    # A report of the reports: `prove` is the gate.
    return 0


def add_ip_options(p, manifest=True):
    """The IP to run on: a DUT, its scope and its spec; with `manifest`, or the IPs of a
    manifest in their place."""
    p.add_argument('dut', nargs='?' if manifest else None, help='DUT module')
    p.add_argument('--scope', required=not manifest,
                   help='scope.yaml of the DUT; every file in its directory is part of the spec')
    p.add_argument('--spec', help='spec module (default: <dut>_spec, or the DUT for an IP '
                                  'that is its own spec)')
    if manifest:
        add_manifest_option(p)


def add_manifest_option(p, required=False):
    p.add_argument('--manifest', required=required,
                   help='YAML file listing the IPs: `ips:` with one `{dut, scope, spec}` entry '
                        'per IP, `spec` optional, scope paths relative to the manifest')


def add_build_options(p):
    """Where the sources are read and the reports written."""
    p.add_argument('--flist', required=True,
                   help='slang command file (-F) with the sources, e.g. from '
                        '`bender script flist-plus`')
    p.add_argument('--builddir', default='build',
                   help='holds the build directory <dut>/ of each IP, with its report.json '
                        '(default: build)')


def add_job_options(p):
    """How the tools of a `gate.Job` run: the options of `prove` and `prepare`."""
    p.add_argument('--timeout', type=int, default=900, help='per tool run, in seconds')
    p.add_argument('--sv2lean', type=shlex.split,
                   default=shlex.split(os.environ.get('SV2LEAN', 'sv2lean')),
                   help='sv2lean command, for --backend sv2lean (default: $SV2LEAN, or sv2lean)')
    p.add_argument('--lake', type=shlex.split,
                   default=shlex.split(os.environ.get('LAKE', 'lake')),
                   help="Lake command, for --backend sv2lean (default: $LAKE, or lake, or elan's)")
    p.add_argument('--lean-proofs', metavar='DIR', type=lambda d: str(Path(d).resolve()),
                   help='directory of the proof module Proofs.lean for --backend sv2lean '
                        '(default: lean_proofs/ next to the scope file)')


def build_parser():
    ap = argparse.ArgumentParser(prog='pulp-formal', description=__doc__)
    sub = ap.add_subparsers(dest='cmd')
    sub.required = True

    p = sub.add_parser('prove', help='run all obligations and write <builddir>/<ip>/report.json')
    add_ip_options(p)
    add_build_options(p)
    add_job_options(p)
    p.add_argument('--yosys', type=shlex.split, default=os.environ.get('YOSYS', 'yosys'))
    p.add_argument('--sby', type=shlex.split, default=os.environ.get('SBY', 'sby'))
    p.add_argument('--backend', choices=backends.NAMES,
                   default=os.environ.get('PULP_FORMAL_BACKEND', backends.DEFAULT),
                   help='tools that elaborate, check and prove (default: $PULP_FORMAL_BACKEND, '
                        'or {})'.format(backends.DEFAULT))
    p.add_argument('--jasper', type=shlex.split, default=os.environ.get('JASPER', 'jg'),
                   help='Jasper command, for --backend jasper (default: $JASPER, or jg)')
    p.add_argument('--jobs', type=int, default=min(8, os.cpu_count() or 1))
    p.set_defaults(func=prove, action='prove')

    q = sub.add_parser('prepare',
                       help='with --backend sv2lean: generate the Lean propositions of every '
                            'obligation, with free parameters, and a proof scaffold; '
                            'proves nothing')
    add_ip_options(q, manifest=False)
    add_build_options(q)
    add_job_options(q)
    q.add_argument('--backend', choices=('sv2lean',), default='sv2lean')
    q.set_defaults(func=prove, action='prepare', manifest=None, jobs=1,
                   yosys=['yosys'], sby=['sby'], jasper=['jg'])

    r = sub.add_parser('review', help='flag the changes since a base revision that need '
                                      'manual functional review of the canonical spec of a DUT')
    add_ip_options(r)
    r.add_argument('--base', required=True,
                   help='base revision, e.g. the target branch of a pull request; changes are '
                        'taken from its merge base with the head')
    r.add_argument('--head', help='head revision (default: the working tree, with its staged, '
                                  'unstaged and untracked changes)')
    r.add_argument('--format', choices=sorted(FORMATS), default='text',
                   help='text (also Markdown), or github: warning annotations')
    r.set_defaults(func=review)

    s = sub.add_parser('status', help='show the verification status of every IP, from the '
                                      'reports of an earlier `prove`')
    add_manifest_option(s, required=True)
    add_build_options(s)
    s.add_argument('--plot', metavar='FILE',
                   help='also draw pie charts of the global metrics, in the format of the '
                        'extension of FILE, e.g. .png; needs pulp-formal[plot]')
    s.set_defaults(func=status)

    return ap


def main(argv=None):
    args = build_parser().parse_args(argv)
    return args.func(args)


if __name__ == '__main__':
    sys.exit(main())
