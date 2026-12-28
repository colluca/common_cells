# pulp-formal

pulp-formal is a formal verification tool for SystemVerilog IPs. It builds the harnesses that check
an IP against its spec, and the spec itself, and runs formal tools on them. You describe what an IP
should do in a spec, and which configurations to check in a scope file. pulp-formal does the rest,
and reports what has been proven.

Its documentation is in [`docs/`](docs). To build and browse it:

```sh
(cd formal/pulp-formal && uv run --extra docs mkdocs serve)   # at http://127.0.0.1:8000
make -C formal pulp_formal_docs    # or a static build, to formal/build/pulp_formal_docs, as CI does
```
