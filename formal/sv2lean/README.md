# sv2lean

sv2lean translates SystemVerilog modules into Lean programs and propositions to prove, with
their parameters left free, so a proof covers every legal parameter value at once. It is the
translator behind [pulp-formal](../pulp-formal/README.md)'s `sv2lean` backend.

Its documentation is in [`docs/`](docs). To build and browse it:

```sh
(cd formal/sv2lean && uv run --extra docs mkdocs serve)   # at http://127.0.0.1:8000
make -C formal sv2lean_docs        # or a static build, to formal/build/sv2lean_docs, as CI does
```
