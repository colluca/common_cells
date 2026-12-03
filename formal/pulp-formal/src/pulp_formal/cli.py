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

from .gate import run_obligations
from .report import VERIFIED, Report
from .scope import ScopeError, load_scope
from .util import tool_version


def tool_versions(args):
    return {'yosys': tool_version(args.yosys, '-V'),
            'sby': tool_version(args.sby, '--version')}


def parse_pairs(values, what):
    pairs = {}
    for v in values:
        key, sep, rest = v.partition('=')
        if not sep or not key or not rest:
            raise SystemExit('{}: expected KEY=VALUE, got {!r}'.format(what, v))
        pairs[key] = rest
    return pairs


def prove(args):
    only = {k: set(v.split(',')) for k, v in parse_pairs(args.only, '--only').items()}
    report = Report(only, tool_versions(args))
    try:
        scope = load_scope(args.scope, args.flist, args.dut, args.spec)
        unknown = set(only) - set(scope['parameters'])
        if unknown:
            raise ScopeError('unknown parameters passed to --only: {}'.format(sorted(unknown)))
    except (OSError, yaml.YAMLError, ScopeError) as e:
        report.set_scope(None, error=str(e))
        return finish(report, Path(args.builddir).resolve() / 'invalid_scope_report.json')

    report.set_scope(scope)
    builddir = Path(args.builddir).resolve() / scope['dut']
    tools = {'yosys': args.yosys, 'sby': args.sby, 'timeout': args.timeout}
    report.add(run_obligations(scope, builddir, only, tools, args.jobs))
    return finish(report, builddir / 'report.json')


def finish(report, path):
    report.write(path)
    report.print_summary(path)
    # Success only for a full run with every obligation proven.
    return 0 if report.claim == VERIFIED else 1


def build_parser():
    ap = argparse.ArgumentParser(prog='pulp-formal', description=__doc__)
    sub = ap.add_subparsers(dest='cmd')
    sub.required = True

    p = sub.add_parser('prove', help='run all obligations and write <builddir>/<ip>/report.json')
    p.add_argument('dut', help='DUT module; also names the build directory')
    p.add_argument('--spec', help='spec module (default: <dut>_spec)')
    p.add_argument('--scope', required=True, help='scope.yaml of the DUT')
    p.add_argument('--flist', required=True,
                   help='slang command file (-F) with the DUT and spec sources, e.g. from '
                        '`bender script flist-plus`')
    # Commands may hold several words, e.g. `oseda yosys`.
    p.add_argument('--yosys', type=shlex.split, default=os.environ.get('YOSYS', 'yosys'))
    p.add_argument('--sby', type=shlex.split, default=os.environ.get('SBY', 'sby'))
    p.add_argument('--builddir', default='build', help='default: build')
    p.add_argument('--jobs', type=int, default=min(8, os.cpu_count() or 1))
    p.add_argument('--timeout', type=int, default=900, help='per tool run, in seconds')
    p.add_argument('--only', action='append', default=[], metavar='PARAM=V1,V2',
                   help='run only these values; the rest is reported MISSING')
    p.set_defaults(func=prove)

    return ap


def main(argv=None):
    args = build_parser().parse_args(argv)
    return args.func(args)


if __name__ == '__main__':
    sys.exit(main())
