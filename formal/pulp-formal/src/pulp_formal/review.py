# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""Whether the changes to a repository need a person to review what the canonical spec of an
IP means.

A proof shows that the RTL meets its spec, never that the spec is right. So a change to an
existing spec is flagged for manual functional review: to the spec module or to the scope, in
particular to its kind, and, for an IP that is its own spec, to its RTL. The review only
warns: the change is reviewed in its pull request, like any other.

The spec of a new IP is not flagged, as all of it is new and reviewed as such. The RTL of an
IP with a separate spec is not flagged either: its proof checks it. No dependencies are
tracked, so an IP without a flagged change may still change meaning, e.g. through a spec it
instantiates or a package its spec uses.
"""

import dataclasses
import re
from pathlib import Path

import pygit2

from .scope import ScopeError, parse_scope

# Files that may declare modules.
HDL_SUFFIXES = ('.sv', '.svh', '.v', '.vh')

# Matched in the whole text, comments included, so a match may be spurious, never missed.
_MODULE = re.compile(r'^\s*(?:module|macromodule)\s+(?:(?:static|automatic)\s+)?'
                     r'([A-Za-z_][A-Za-z0-9_$]*)', re.M)

# The kind of spec of an IP whose scope file is missing at a revision, or cannot be read.
ABSENT = 'none'
INVALID = 'invalid scope'

# A diff with the working tree also lists each untracked file, but no ignored one.
_WORKDIR_DIFF = pygit2.GIT_DIFF_INCLUDE_UNTRACKED | pygit2.GIT_DIFF_RECURSE_UNTRACKED_DIRS


@dataclasses.dataclass(frozen=True)
class Finding:
    """A changed file that needs manual functional review, and why."""
    path: str     # relative to the root of the repository
    title: str
    message: str
    line: int = None  # the first changed line of its new version; None if it has none


@dataclasses.dataclass
class Review:
    """The review of one IP."""
    dut: str
    base: str
    head: str        # None for the working tree
    new: bool        # the IP has no spec at the merge base, so nothing is flagged
    findings: list


class ReviewError(Exception):
    """The revisions could not be compared."""


def _locate(cwd, scope):
    """The repository that holds `cwd`, its root, and the path in it of `scope`, a path
    relative to `cwd`."""
    cwd = Path(cwd).resolve()
    git_dir = pygit2.discover_repository(str(cwd))
    if git_dir is None:
        raise ReviewError('{} is not in a git repository'.format(cwd))
    repo = pygit2.Repository(git_dir)
    if repo.workdir is None:
        raise ReviewError('{} is a bare repository'.format(git_dir))
    top = Path(repo.workdir).resolve()
    try:
        return repo, top, (cwd / scope).resolve().relative_to(top).as_posix()
    except ValueError:
        raise ReviewError('the scope {} is not in the repository {}'.format(scope, top))


def _commit(repo, rev):
    try:
        return repo.revparse_single(rev).peel(pygit2.Commit)
    except (KeyError, ValueError, pygit2.GitError) as e:
        raise ReviewError('unknown revision {}: {}'.format(rev, e))


def _read_tree(tree, path):
    """The text of `path` in `tree`, or None if it is not a file there."""
    try:
        obj = tree[path]
    except KeyError:
        return None
    return obj.data.decode(errors='replace') if isinstance(obj, pygit2.Blob) else None


class _Changes:
    """The changes from the merge base of `base` and `head` to `head`, in the repository
    `repo` with its root at `top`. `head` is a revision, or None for the working tree, with
    HEAD as its revision."""

    def __init__(self, repo, top, base, head):
        head_commit = _commit(repo, head or 'HEAD')
        merge_base = repo.merge_base(_commit(repo, base).id, head_commit.id)
        if merge_base is None:
            raise ReviewError('{} and {} have no merge base'.format(base, head or 'HEAD'))
        self._top, self._merge_base, self._head = top, merge_base, head
        self._old = repo[merge_base].tree
        self._new = None if head is None else head_commit.tree

    def changed(self):
        """The changed files, sorted, each with the first changed line of its new version
        (see `_first_line`). Without rename detection, a renamed file is listed under both of
        its paths."""
        try:
            if self._new is None:
                diff = self._old.diff_to_workdir(_WORKDIR_DIFF)
            else:
                diff = self._old.diff_to_tree(self._new)
        except pygit2.GitError as e:
            raise ReviewError('cannot compare {} with {}: {}'.format(
                self._merge_base, self._head or 'the working tree', e))
        lines = {}
        for patch in diff:
            for f in (patch.delta.old_file, patch.delta.new_file):
                lines[f.path] = lines.get(f.path) or _first_line(patch)
        return sorted(lines.items())

    def old(self, path):
        """The text of `path` at the merge base, or None if it is not a file there."""
        return _read_tree(self._old, path)

    def new(self, path):
        """The text of `path` at the head, or None if it is not a file there."""
        if self._new is not None:
            return _read_tree(self._new, path)
        path = self._top / path
        return path.read_text(encoding='utf-8', errors='replace') if path.is_file() else None


def _first_line(patch):
    """The first line of the new version of a file that `patch` adds or changes, or, if it
    only deletes lines, the first line of the new version that it shows. None if it shows no
    line of the new version, e.g. for a deleted file."""
    for hunk in patch.hunks:
        for line in hunk.lines:
            if line.origin == '+':
                return line.new_lineno
    for hunk in patch.hunks:
        if hunk.new_lines:
            return hunk.new_start
    return None


def _kind(text):
    if text is None:
        return ABSENT
    try:
        return parse_scope(text)['spec_kind']
    except ScopeError:
        return INVALID


def _watched(dut, spec, kinds):
    """The modules whose changes are flagged, with the title and message of their findings,
    by the kinds of spec of the IP at the merge base and at the head. A scope that cannot be
    read may be of any kind."""
    watched = {}
    if {'rtl', INVALID} & set(kinds):
        watched[dut] = ('RTL-as-spec changed',
                        'declares {}, whose RTL is its own canonical spec'.format(dut))
    if {'executable', 'properties', INVALID} & set(kinds):
        watched[spec] = ('Canonical spec changed',
                         'declares {}, the canonical spec of {}'.format(spec, dut))
    return watched


def _declared(changes, path):
    """The modules that the old or the new version of the file `path` declares."""
    if not path.endswith(HDL_SUFFIXES):
        return set()
    return set(_MODULE.findall('\n'.join(
        t for t in (changes.old(path), changes.new(path)) if t is not None)))


def review(dut, scope, base, head=None, spec=None, cwd='.'):
    """The review of the changes from the merge base of `base` and `head` to `head`, in the
    git repository at `cwd`, for the IP `dut`. `head` is a revision, or None for the working
    tree, with its staged, unstaged and untracked (but not ignored) changes, and HEAD as its
    revision. `scope` is the path of the scope file of the IP, relative to `cwd`. The spec
    module is `spec`, by default `<dut>_spec`, or the DUT itself for an IP that is its own
    spec. A module is found in the files that declare it, in their old or new version."""
    repo, top, scope_path = _locate(cwd, scope)
    changes = _Changes(repo, top, base, head)
    old_kind = _kind(changes.old(scope_path))
    # A new IP has nothing to compare: all of its spec is new, and reviewed as such.
    if old_kind == ABSENT:
        return Review(dut, base, head, True, [])
    kinds = (old_kind, _kind(changes.new(scope_path)))
    watched = _watched(dut, spec or dut + '_spec', kinds)
    findings = []
    for path, line in changes.changed():
        if path == scope_path:
            findings.append(_scope_finding(dut, path, line, kinds))
        for module in sorted(_declared(changes, path) & set(watched)):
            findings.append(Finding(path, *watched[module], line=line))
    return Review(dut, base, head, False, findings)


def _scope_finding(dut, path, line, kinds):
    old, new = kinds
    if new == ABSENT:
        return Finding(path, 'Spec removed', '{} loses its canonical spec of kind {}'.format(
            dut, old), line)
    if old != new:
        return Finding(path, 'Spec kind changed',
                       'the canonical spec of {} changes from kind {} to {}'.format(
                           dut, old, new), line)
    return Finding(path, 'Scope changed',
                   'what is checked for {} changes, e.g. its parameter values'.format(dut),
                   line)


def format_text(result):
    """One list item for a terminal, which is also Markdown."""
    span = 'from {} to {}'.format(result.base, result.head or 'the working tree')
    if result.new:
        return '- {}: nothing flagged {}: its spec is new, and reviewed as such\n'.format(
            result.dut, span)
    if not result.findings:
        return '- {}: no change {} needs functional review of its spec\n'.format(
            result.dut, span)
    n = len(result.findings)
    lines = ['- {}: {} {} {} need{} functional review of its spec:'.format(
        result.dut, n, 'change' if n == 1 else 'changes', span, 's' if n == 1 else '')]
    lines += ['  - `{}`: {}: {}'.format(f.path, f.title, f.message) for f in result.findings]
    return '\n'.join(lines) + '\n'


def _escape(text, prop=False):
    text = text.replace('%', '%25').replace('\r', '%0D').replace('\n', '%0A')
    return text.replace(':', '%3A').replace(',', '%2C') if prop else text


def format_github(result):
    """GitHub Actions workflow commands: one warning annotation per finding, on the first
    changed line of its file, so that a pull request shows it in its diff. A finding without
    such a line, e.g. on a deleted file, is annotated on the whole file."""
    out = []
    for f in result.findings:
        where = _escape(f.path, True) + (',line={}'.format(f.line) if f.line else '')
        out.append('::warning file={},title={}::{}\n'.format(
            where, _escape(f.title + ', needs functional review', True), _escape(f.message)))
    return ''.join(out)


FORMATS = {'text': format_text, 'github': format_github}
