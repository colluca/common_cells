# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""Which changes the review of an IP flags for manual functional review, on a small git
repository.

The base revision has an IP with an executable spec (ip_exe), an IP that is its own spec
(ip_rtl), and other files. Each test changes some of them and checks the findings for each IP.
"""

import contextlib
import io
import os
import subprocess

import pytest

from pulp_formal import cli, review

IPS = ('ip_exe', 'ip_rtl')

BASE = {
    'formal/ip_exe/scope.yaml': 'parameters:\n  Width: [1, 2]\n',
    'formal/ip_exe/ip_exe_spec.sv': 'module ip_exe_spec; endmodule\n',
    'formal/ip_rtl/scope.yaml': 'spec_kind: rtl\nparameters:\n  Width: [1, 2]\n',
    'src/ip_exe.sv': 'module ip_exe; endmodule\n',
    'src/ip_rtl.sv': '// A composition.\nmodule ip_rtl; endmodule\n',
    'src/other.sv': 'module other; endmodule\n',
    'src/util_pkg.sv': 'package util_pkg; endpackage\n',
    'include/macros.svh': '`define ONE 1\n',
    'Bender.yml': 'sources: []\n',
}


class Repo:
    def __init__(self, path):
        self.path = path
        path.mkdir()
        # Isolated from the user's and the system's git configuration.
        self.env = dict(os.environ, HOME=str(path), GIT_CONFIG_NOSYSTEM='1',
                        GIT_AUTHOR_NAME='test', GIT_AUTHOR_EMAIL='test@example.invalid',
                        GIT_COMMITTER_NAME='test', GIT_COMMITTER_EMAIL='test@example.invalid')
        self.git('init', '-q')

    def git(self, *args):
        subprocess.run(['git'] + list(args), cwd=str(self.path), env=self.env, check=True,
                       stdout=subprocess.DEVNULL)

    def write(self, files):
        for name, text in files.items():
            path = self.path / name
            if text is None:
                path.unlink()
                continue
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)

    def commit(self, files):
        self.write(files)
        self.git('add', '-A')
        self.git('commit', '-q', '--allow-empty', '-m', 'change')

    def review(self, dut, base='base', head='HEAD', **kwargs):
        return review.review(dut, 'formal/{}/scope.yaml'.format(dut), base, head,
                             cwd=self.path, **kwargs)

    def flagged(self, dut, **kwargs):
        return flagged(self.review(dut, **kwargs))

    def all_flagged(self):
        """{dut: flagged} for the IPs of the base revision."""
        return {dut: self.flagged(dut) for dut in IPS}


def flagged(result):
    return {(f.path, f.title) for f in result.findings}


@pytest.fixture
def repo(tmp_path):
    r = Repo(tmp_path / 'repo')
    r.commit(BASE)
    r.git('tag', 'base')
    return r


def test_no_change(repo):
    repo.commit({})
    for dut in IPS:
        result = repo.review(dut)
        assert not result.new and result.findings == []
        assert 'no change from base to HEAD needs' in review.format_text(result)


def test_rtl_with_a_separate_spec_is_not_flagged(repo):
    # Its proof checks it.
    repo.commit({'src/ip_exe.sv': 'module ip_exe; wire w; endmodule\n',
                 'src/other.sv': 'module other; wire w; endmodule\n'})
    assert repo.all_flagged() == {'ip_exe': set(), 'ip_rtl': set()}


def test_spec_change(repo):
    # Only the spec module is watched, not the other files next to it.
    repo.commit({'formal/ip_exe/ip_exe_spec.sv': 'module ip_exe_spec; wire w; endmodule\n',
                 'formal/ip_exe/helper.sv': 'module helper; endmodule\n',
                 'formal/ip_exe/notes.txt': 'notes\n'})
    assert repo.all_flagged() == {
        'ip_exe': {('formal/ip_exe/ip_exe_spec.sv', 'Canonical spec changed')},
        'ip_rtl': set()}


def test_spec_moved_to_another_directory(repo):
    # Found by its file name, wherever it is.
    repo.git('mv', 'formal/ip_exe/ip_exe_spec.sv', 'src/ip_exe_spec.sv')
    repo.commit({})
    assert repo.flagged('ip_exe') == {('formal/ip_exe/ip_exe_spec.sv', 'Canonical spec changed'),
                                      ('src/ip_exe_spec.sv', 'Canonical spec changed')}


def test_named_spec_module(repo):
    repo.commit({'lib/golden_exe.sv': 'module golden_exe; endmodule\n'})
    assert repo.flagged('ip_exe') == set()
    assert repo.flagged('ip_exe', spec='golden_exe') == {('lib/golden_exe.sv',
                                                          'Canonical spec changed')}


def test_rtl_as_spec_change(repo):
    repo.commit({'src/ip_rtl.sv': 'module ip_rtl; wire w; endmodule\n'})
    result = repo.review('ip_rtl')
    [f] = result.findings
    assert (f.path, f.title) == ('src/ip_rtl.sv', 'RTL-as-spec changed')
    assert 'ip_rtl' in f.message
    assert review.format_text(result).splitlines() == [
        '- ip_rtl: 1 change from base to HEAD needs functional review of its spec:',
        '  - `src/ip_rtl.sv`: RTL-as-spec changed: declares ip_rtl, whose RTL is its own '
        'canonical spec']
    assert repo.flagged('ip_exe') == set()


def test_rtl_as_spec_moved_to_another_file(repo):
    # The file named after the module is removed; the new file is not the module's.
    repo.git('mv', 'src/ip_rtl.sv', 'src/moved.sv')
    repo.commit({})
    assert repo.flagged('ip_rtl') == {('src/ip_rtl.sv', 'RTL-as-spec changed')}


def test_other_files_that_declare_the_spec_module_are_not_flagged(repo):
    repo.commit({'src/other.sv': 'module other; endmodule\nmodule ip_exe_spec; endmodule\n'})
    assert repo.flagged('ip_exe') == set()


@pytest.mark.parametrize('ip, files, old, new', [
    ('ip_exe', {'formal/ip_exe/scope.yaml': 'spec_kind: rtl\nparameters:\n  Width: [1, 2]\n',
                'formal/ip_exe/ip_exe_spec.sv': None},
     'executable', 'rtl'),
    ('ip_rtl', {'formal/ip_rtl/scope.yaml': 'spec_kind: properties\nparameters:\n  Width: [1, 2]\n'},
     'rtl', 'properties'),
])
def test_spec_kind_change(repo, ip, files, old, new):
    # The RTL changes too: it is flagged whether it is its own spec before or after.
    files['src/{}.sv'.format(ip)] = 'module {}; wire w; endmodule\n'.format(ip)
    repo.commit(files)
    scope = 'formal/{}/scope.yaml'.format(ip)
    findings = {f.path: f for f in repo.review(ip).findings}
    assert findings[scope].title == 'Spec kind changed'
    assert 'from kind {} to {}'.format(old, new) in findings[scope].message
    assert findings['src/{}.sv'.format(ip)].title == 'RTL-as-spec changed'


def test_scope_change(repo):
    repo.commit({'formal/ip_exe/scope.yaml': 'parameters:\n  Width: [1]\n'})
    assert repo.all_flagged() == {'ip_exe': {('formal/ip_exe/scope.yaml', 'Scope changed')},
                                  'ip_rtl': set()}


@pytest.mark.parametrize('kind', ['executable', 'rtl'])
def test_new_spec_is_not_flagged(repo, kind):
    # All of it is new, and reviewed as such.
    repo.commit({'formal/ip_new/scope.yaml': 'spec_kind: {}\nparameters:\n  N: [1]\n'.format(kind),
                 'formal/ip_new/ip_new_spec.sv': 'module ip_new_spec; endmodule\n',
                 'src/ip_new.sv': 'module ip_new; endmodule\n'})
    result = repo.review('ip_new')
    assert result.new and result.findings == []
    assert 'its spec is new' in review.format_text(result)


def test_spec_removed(repo):
    repo.commit({'formal/ip_exe/scope.yaml': None, 'formal/ip_exe/ip_exe_spec.sv': None})
    assert repo.flagged('ip_exe') == {('formal/ip_exe/scope.yaml', 'Spec removed'),
                                      ('formal/ip_exe/ip_exe_spec.sv', 'Canonical spec changed')}


def test_unreadable_scope_is_flagged_conservatively(repo):
    repo.commit({'formal/ip_exe/scope.yaml': 'spec_kind: [\n',
                 'src/ip_exe.sv': 'module ip_exe; wire w; endmodule\n'})
    findings = {f.path: f for f in repo.review('ip_exe').findings}
    assert findings['formal/ip_exe/scope.yaml'].title == 'Spec kind changed'
    assert review.INVALID in findings['formal/ip_exe/scope.yaml'].message
    # It may now be its own spec.
    assert findings['src/ip_exe.sv'].title == 'RTL-as-spec changed'


def test_shared_files_are_not_flagged(repo):
    # No dependencies are tracked.
    repo.commit({'src/util_pkg.sv': 'package util_pkg; localparam int A = 1; endpackage\n',
                 'include/macros.svh': '`define ONE 2\n',
                 'Bender.yml': 'sources: [a.sv]\n'})
    assert repo.all_flagged() == {'ip_exe': set(), 'ip_rtl': set()}


def test_working_tree(repo):
    # Without a head revision, committed, staged, unstaged and untracked changes all count,
    # ignored files do not.
    repo.commit({'formal/ip_exe/scope.yaml': 'parameters:\n  Width: [1]\n'})
    repo.write({'src/ip_rtl.sv': 'module ip_rtl; wire w; endmodule\n'})
    repo.git('add', 'src/ip_rtl.sv')
    repo.write({'formal/ip_exe/ip_exe_spec.sv': None,
                'spec/ip_exe_spec.sv': 'module ip_exe_spec; endmodule\n',
                '.gitignore': 'ignored.sv\n',
                'src/ignored.sv': 'module ip_rtl; endmodule\n'})
    assert repo.flagged('ip_exe', head=None) == {
        ('formal/ip_exe/scope.yaml', 'Scope changed'),
        ('formal/ip_exe/ip_exe_spec.sv', 'Canonical spec changed'),
        ('spec/ip_exe_spec.sv', 'Canonical spec changed')}
    assert repo.flagged('ip_rtl', head=None) == {('src/ip_rtl.sv', 'RTL-as-spec changed')}
    assert 'to the working tree' in review.format_text(repo.review('ip_exe', head=None))
    # With a head revision, only what is committed counts.
    assert repo.all_flagged() == {'ip_exe': {('formal/ip_exe/scope.yaml', 'Scope changed')},
                                  'ip_rtl': set()}


def test_changes_are_taken_from_the_merge_base(repo):
    # A change on the base branch after the head branched off is not part of the head.
    repo.git('checkout', '-q', '-b', 'feature')
    repo.commit({'src/other.sv': 'module other; wire w; endmodule\n'})
    repo.git('checkout', '-q', 'base')
    repo.git('checkout', '-q', '-b', 'target')
    repo.commit({'formal/ip_exe/ip_exe_spec.sv': 'module ip_exe_spec; wire w; endmodule\n'})
    assert repo.flagged('ip_exe', base='target', head='feature') == set()


def test_scope_outside_the_repository(repo, tmp_path):
    with pytest.raises(review.ReviewError, match='not in the repository'):
        review.review('ip_exe', str(tmp_path / 'scope.yaml'), 'base', cwd=repo.path)


def run_cli(*argv):
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        rc = cli.main(['review'] + list(argv))
    return rc, out.getvalue()


def test_cli_warns_without_failing(repo, monkeypatch):
    repo.commit({'src/ip_rtl.sv': 'module ip_rtl; wire w; endmodule\n'})
    # The scope is relative to the current directory, the paths flagged to the root of the
    # repository.
    monkeypatch.chdir(str(repo.path / 'src'))
    argv = ['ip_rtl', '--scope', '../formal/ip_rtl/scope.yaml', '--base', 'base']
    rc, out = run_cli(*argv + ['--format', 'github'])
    assert rc == 0
    assert out == ('::warning file=src/ip_rtl.sv,line=1,title=RTL-as-spec changed%2C needs '
                   'functional review::declares ip_rtl, whose RTL is its own canonical spec\n')
    rc, out = run_cli(*argv)
    assert rc == 0
    assert out.splitlines()[0] == ('- ip_rtl: 1 change from base to the working tree needs '
                                   'functional review of its spec:')


def test_cli_fails_if_the_revisions_cannot_be_compared(repo, monkeypatch):
    monkeypatch.chdir(str(repo.path))
    with pytest.raises(SystemExit) as e:
        run_cli('ip_exe', '--scope', 'formal/ip_exe/scope.yaml', '--base', 'no-such-revision')
    assert 'pulp-formal review' in str(e.value.code)


def test_cli_reviews_every_ip_of_a_manifest(repo, monkeypatch):
    repo.commit({'src/ip_rtl.sv': 'module ip_rtl; wire w; endmodule\n',
                 'formal/ip_exe/ip_exe_spec.sv': 'module ip_exe_spec; wire w; endmodule\n'})
    # Outside the repository, with scopes relative to the manifest.
    manifest = repo.path.parent / 'manifest.yaml'
    manifest.write_text('ips:\n' + ''.join(
        '  - {{dut: {0}, scope: repo/formal/{0}/scope.yaml}}\n'.format(dut) for dut in IPS))
    monkeypatch.chdir(str(repo.path))
    rc, out = run_cli('--manifest', str(manifest), '--base', 'base', '--format', 'github')
    assert rc == 0
    singles = [run_cli(dut, '--scope', 'formal/{}/scope.yaml'.format(dut), '--base', 'base',
                       '--format', 'github')[1] for dut in IPS]
    assert out == ''.join(singles) and all(singles)


def test_cli_names_the_ip_whose_review_fails(repo, tmp_path, monkeypatch):
    manifest = tmp_path / 'manifest.yaml'
    manifest.write_text('ips:\n  - {dut: ip_exe, scope: repo/formal/ip_exe/scope.yaml}\n'
                        '  - {dut: ip_out, scope: elsewhere/scope.yaml}\n')
    monkeypatch.chdir(str(repo.path))
    with pytest.raises(SystemExit) as e:
        run_cli('--manifest', str(manifest), '--base', 'base')
    assert 'pulp-formal review: ip_out: the scope' in str(e.value.code)


def test_github_annotations_are_escaped():
    result = review.Review('ip', 'base', None, False,
                           [review.Finding('a,b:c.sv', 'T', '100%\nnext')])
    assert review.format_github(result) == (
        '::warning file=a%2Cb%3Ac.sv,title=T%2C needs functional review::100%25%0Anext\n')


@pytest.mark.parametrize('head', ['HEAD', None])
def test_findings_are_on_the_first_changed_line(repo, head):
    # So that GitHub shows their annotations in the diff of a pull request.
    repo.commit({'formal/ip_exe/scope.yaml': 'parameters:\n  Width: [1]\n',
                 'src/ip_rtl.sv': '// A composition.\n// Of nothing.\nmodule ip_rtl; endmodule\n',
                 'formal/ip_exe/ip_exe_spec.sv': None})
    lines = {f.path: f.line for dut in IPS for f in repo.review(dut, head=head).findings}
    assert lines == {'formal/ip_exe/scope.yaml': 2, 'src/ip_rtl.sv': 2,
                     # A deleted file has no line to annotate.
                     'formal/ip_exe/ip_exe_spec.sv': None}
    out = review.format_github(repo.review('ip_rtl', head=head))
    assert out.startswith('::warning file=src/ip_rtl.sv,line=2,title=')


def test_only_deleted_lines(repo):
    # The first line of the new version that the diff shows.
    repo.commit({'formal/ip_exe/scope.yaml': 'parameters:\n'})
    assert [f.line for f in repo.review('ip_exe').findings] == [1]
