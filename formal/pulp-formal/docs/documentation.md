# Documentation

This site is built by [MkDocs](https://www.mkdocs.org/) from [`mkdocs.yml`](../mkdocs.yml): the pages in `docs/`, and the reference of the Python package, generated from its docstrings by mkdocstrings (which reads the sources without importing them).

```sh
(cd formal/pulp-formal && uv run --extra docs mkdocs serve)   # at http://127.0.0.1:8000
make -C formal pulp_formal_docs    # or a static build, to formal/build/pulp_formal_docs, as CI does
```

- **Links to files outside `docs/`** are written relative to the page, like any link, and go to copies of the files in the checkout, which the site carries under `_files/`: a highlighted page for each file, with `#L<n>` anchors for its lines, and a listing for each directory.
  So they can be checked before the site is deployed, with `mkdocs serve` too.
  With `PULP_FORMAL_DOCS_LOCAL=0` (as an environment variable or a `make` variable) they go to the repository on GitHub instead, as the deployed site needs.
  See [`mkdocs_hooks.py`](../mkdocs_hooks.py).
- **Links to a module** of the package go to its reference page, `api/<module>.md`, e.g. [`harnesses.py`](api/harnesses.md).
- **Inline SystemVerilog** is highlighted when prefixed with `#!sv`, e.g. `#!sv a[W-1:0]` is written `` `#!sv a[W-1:0]` ``.
