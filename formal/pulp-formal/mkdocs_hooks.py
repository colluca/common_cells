# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""Rewrite the links of the documentation pages to files of the repository outside docs/.

A page links to such a file by its path relative to the page. On the site, the link goes to a
copy of the file in this checkout, which the site carries under _files/: a highlighted page for
each file, and a listing for each directory. That checks the site before it is deployed, with
`mkdocs build` as with `mkdocs serve` (where a browser would not follow file:// links). With the
environment variable PULP_FORMAL_DOCS_LOCAL set to 0, the link goes to the file in the repository
on GitHub instead, as for the deployed site.

The reference links each object to its source in the same way: the templates in templates/ put
after its heading the link that griffe makes to the object's lines on GitHub, which goes to the
local copy of the file when the site carries one.
"""

import html
import os
import posixpath
import re
import subprocess
from pathlib import Path

from mkdocs.structure.files import File, InclusionLevel

# The link to the repository's files on GitHub.
_REPO = "https://github.com/pulp-platform/common_cells"
_BRANCH = "master"
_REPO_FILES = f"{_REPO}/blob/{_BRANCH}"
# Where the site carries the local files.
_LOCAL_DIR = "_files"
# Included even under a directory like .github/, which mkdocs excludes by default.
_INCLUDED = InclusionLevel.INCLUDED

# An inline Markdown link `[text](target)`, with a target that is not a URL or an anchor.
_LINK = re.compile(r"\]\((?![a-z]+:|#)([^)\s]+)\)")
# A link of the reference to a file on GitHub, or to its lines `#L<first>-L<last>`.
_SOURCE_LINK = re.compile(r'href="' + re.escape(_REPO_FILES) + r'/([^"#]+)(?:#L(\d+)-L\d+)?"')


def _local():
    return os.environ.get("PULP_FORMAL_DOCS_LOCAL", "1") != "0"


def _repo_root(config):
    return Path(config.config_file_path).resolve().parent.parents[1]


def _repo_target(config, page_src_uri, target):
    """The path in the repository and the fragment of a link target of a page, or None for a
    target inside docs/."""
    path, _, fragment = target.partition("#")
    docs = Path(config.docs_dir).resolve()
    file = (docs / posixpath.dirname(page_src_uri) / path).resolve()
    if file.is_relative_to(docs):
        return None
    return file.relative_to(_repo_root(config)).as_posix(), fragment


def _local_url(path, is_dir):
    """The site path of the page for a file or directory of the repository."""
    return f"{_LOCAL_DIR}/{path}/index.html" if is_dir else f"{_LOCAL_DIR}/{path}.html"


def on_config(config):
    # Griffe links each object to its lines on GitHub, in the repository and at the commit given
    # here rather than at the commit checked out and its remote `origin`, which may be a fork.
    os.environ["GRIFFE_GIT_REMOTE_URL"] = _REPO
    os.environ["GRIFFE_GIT_COMMIT_HASH"] = _BRANCH
    return config


def _source_dir(config):
    """The directory of the Python package in the repository, which the reference links to."""
    src = Path(config.config_file_path).resolve().parent / "src"
    return src.relative_to(_repo_root(config)).as_posix()


def on_files(files, config):
    if not _local():
        return files
    root = _repo_root(config)
    tracked = subprocess.run(
        ["git", "ls-files", "--cached", "--others", "--exclude-standard"],
        cwd=root, capture_output=True, text=True, check=True,
    ).stdout.splitlines()
    targets = {_source_dir(config)}
    for page in files.documentation_pages():
        for target in _LINK.findall(Path(page.abs_src_path).read_text(encoding="utf-8")):
            repo_target = _repo_target(config, page.src_uri, target)
            if repo_target:
                targets.add(repo_target[0])
    # The files linked, and those under a directory linked, with the directories down to them.
    pages, dirs = set(), set()
    for path in tracked:
        for target in targets:
            if path == target:
                pages.add(path)
            elif path.startswith(target + "/"):
                pages.add(path)
                parts = path.split("/")
                for n in range(target.count("/") + 1, len(parts)):
                    dirs.add("/".join(parts[:n]))
    for path in pages:
        if (root / path).is_file():
            files.append(File.generated(config, _local_url(path, False),
                                        content=_file_page(path, root / path),
                                        inclusion=_INCLUDED))
    for path in dirs:
        children = sorted({p[len(path) + 1:].split("/")[0] for p in pages | dirs
                           if p.startswith(path + "/")})
        files.append(File.generated(config, _local_url(path, True),
                                    content=_dir_page(path, children, dirs),
                                    inclusion=_INCLUDED))
    return files


def _file_page(path, file):
    from pygments import highlight
    from pygments.formatters import HtmlFormatter
    from pygments.lexers import TextLexer, get_lexer_for_filename
    from pygments.util import ClassNotFound

    text = file.read_text(encoding="utf-8", errors="replace")
    try:
        lexer = get_lexer_for_filename(file.name, text)
    except ClassNotFound:
        lexer = TextLexer()
    # Line n is at the anchor L-n: a link to #Ln, as on GitHub, is rewritten to it.
    # The encoding goes in the page's charset, without which a browser misreads Unicode such as ∧.
    formatter = HtmlFormatter(full=True, title=path, linenos="table", lineanchors="L",
                              anchorlinenos=True, encoding="utf-8")
    return highlight(text, lexer, formatter)


def _dir_page(path, children, dirs):
    items = []
    if posixpath.dirname(path) in dirs:
        items.append('<li><a href="../index.html">..</a></li>')
    for child in children:
        is_dir = f"{path}/{child}" in dirs
        href = f"{child}/index.html" if is_dir else f"{child}.html"
        name = html.escape(child + ("/" if is_dir else ""))
        items.append(f'<li><a href="{html.escape(href)}">{name}</a></li>')
    title = html.escape(path + "/")
    return (f"<!DOCTYPE html>\n<html><head><meta charset=\"utf-8\"><title>{title}</title></head>\n"
            f"<body><h1>{title}</h1>\n<ul>\n" + "\n".join(items) + "\n</ul></body></html>\n")


def on_page_markdown(markdown, page, config, files):
    # From the page to the site's root, which _files/ is under.
    up = "../" * page.file.src_uri.count("/")

    def rewrite(match):
        repo_target = _repo_target(config, page.file.src_uri, match.group(1))
        if not repo_target:
            return match.group(0)
        path, fragment = repo_target
        if _local():
            for is_dir in (False, True):
                if files.get_file_from_path(_local_url(path, is_dir)):
                    line = re.fullmatch(r"L(\d+)", fragment)
                    anchor = f"#L-{line.group(1)}" if line else f"#{fragment}" if fragment else ""
                    return f"]({up}{_local_url(path, is_dir)}{anchor})"
        return f"]({_REPO_FILES}/{path}{'#' + fragment if fragment else ''})"

    return _LINK.sub(rewrite, markdown)


def on_page_content(html_text, page, config, files):
    if not _local():
        return html_text
    # From the page's URL to the site's root, which _files/ is under.
    up = "../" * page.url.count("/")

    def rewrite(match):
        path, line = match.groups()
        if not files.get_file_from_path(_local_url(path, False)):
            return match.group(0)
        return f'href="{up}{_local_url(path, False)}{f"#L-{line}" if line else ""}"'

    return _SOURCE_LINK.sub(rewrite, html_text)
