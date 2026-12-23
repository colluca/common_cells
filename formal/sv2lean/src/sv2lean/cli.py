# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""Command-line interface.

    sv2lean translate --flist sources.f --top cc_binary_to_gray --out build/sv2lean
    sv2lean translate --flist sources.f --file pf_conformance.sv \\
        --objectives objectives.json --out build/sv2lean
    sv2lean lean-path

`translate` is the default command: `sv2lean --flist sources.f --top ... --out ...` is the same
as `sv2lean translate --flist sources.f --top ... --out ...`.

A translation reads the sources with slang's driver (the command file `-F`, defines, etc.),
translates each top module and every module it instantiates, and
writes Lean modules, objectives, IR dumps, a source map and a manifest. A failed translation
writes `diagnostics.json` and exits with status 1, with the location of the first construct
it cannot translate. A translation is not a verification result.
"""

import argparse
import json
import shutil
import sys
from pathlib import Path

from . import __version__, emit, objectives
from .diagnostics import TranslationError
from .lower import Translator
from .manifest import LEAN_DIR
from .slang_source import Reader, Sources


def translate(args):
    """Run the `translate` command.

    Translates the top modules passed with `--top` or specified in the objectives file
    passed with `--objectives`, and every module they instantiate. The result is written to
    the output directory, deleting whatever was there before. If the translation fails,
    the error is printed and written to `diagnostics.json`.

    Returns 0 on success and 1 if the translation failed.
    """
    out = Path(args.out)
    if out.exists():
        shutil.rmtree(str(out))
    out.mkdir(parents=True)
    try:
        specs = []
        if args.objectives:
            specs = objectives.read(args.objectives)
        tops = args.top or [s['top'] for s in specs]
        sources = Sources(args.flist, args.file, args.define, args.base)
        tr = Translator(Reader(sources))
        for top in tops:
            tr.module(top, None)
        man = emit.write(out, tr, specs, sources)
    except TranslationError as e:
        (out / 'diagnostics.json').write_text(json.dumps([e.to_dict()], indent=1) + '\n')
        sys.stderr.write('sv2lean: {}\n'.format(e))
        return 1
    (out / 'diagnostics.json').write_text('[]\n')
    print('sv2lean: translated {} into {}'.format(', '.join(m['name'] for m in man['modules']),
                                                  out))
    return 0


def build_parser():
    """Build the argument parser for the `sv2lean` command and its subcommands.
    """
    ap = argparse.ArgumentParser(prog='sv2lean', description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--version', action='version', version='sv2lean ' + __version__)
    sub = ap.add_subparsers(dest='cmd')
    sub.required = True
    t = sub.add_parser('translate', help='translate SV modules into Lean')
    t.add_argument('--flist', help='slang command file (-F) with the sources')
    t.add_argument('--file', action='append', default=[], help='an extra source file')
    t.add_argument('-D', '--define', action='append', default=[], metavar='NAME[=VALUE]')
    # What to translate: modules by name, or the top modules of objectives, never both.
    what = t.add_mutually_exclusive_group(required=True)
    what.add_argument('--top', action='append', default=[], help='a module to translate')
    what.add_argument('--objectives', metavar='FILE',
                      help='JSON file of objectives, whose structure is given by the schema '
                           '{}; translates the top module of each objective'.format(
                               objectives.SCHEMA_PATH))
    t.add_argument('--base', help='directory that source locations are relative to')
    t.add_argument('--out', required=True, help='output directory (replaced)')
    t.set_defaults(func=translate)
    p = sub.add_parser('lean-path', help="print the directory of sv2lean's Lean library")
    p.set_defaults(func=lambda a: print(LEAN_DIR) or 0)
    return ap


COMMANDS = ('translate', 'lean-path')


def main(argv=None):
    """Entry point of the `sv2lean` command.

    Parses the command line and runs the chosen
    subcommand. If the first argument is not a subcommand, `translate` is assumed, so
    `sv2lean --top x --out y` works like `sv2lean translate --top x --out y`.

    Returns the exit status.
    """
    argv = sys.argv[1:] if argv is None else list(argv)
    # `translate` is the default command: argparse has no default subcommand, so insert it
    # when the first argument names no command and asks for no top-level help or version.
    if argv and argv[0] not in COMMANDS + ('-h', '--help', '--version'):
        argv = ['translate'] + argv
    args = build_parser().parse_args(argv)
    return args.func(args)


if __name__ == '__main__':
    sys.exit(main())
