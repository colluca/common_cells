# Usage

Requirements: [uv](https://docs.astral.sh/uv/), which installs sv2lean with Python 3.12 and the
dependencies locked in [`uv.lock`](../uv.lock), and elan for the Lean toolchain (pinned in
[`lean/lean-toolchain`](../lean/lean-toolchain)).

```sh
uv sync --project formal/sv2lean --extra test   # formal/sv2lean/.venv
source formal/sv2lean/.venv/bin/activate
(cd formal/sv2lean/lean && lake build)       # SVCore and ASIClib

# Translate a top module and everything it instantiates
sv2lean translate --flist build/formal.flist -D SYNTHESIS --top cc_binary_to_gray --out out/

# Translate a harness together with its proof objectives (as pulp-formal does)
sv2lean translate --flist build/formal.flist -D SYNTHESIS --file pf_conformance.sv \
    --objectives objectives.json --out out/

sv2lean lean-path                            # the path where the Lean SVCore library is installed
```

`--objectives` takes an _objectives_ file as described in the [Verification](verification.md#the-objectives-file) page, and translates the top module of each
objective. It cannot be combined with `--top`. With `--top`, sv2lean translates the modules
only: it lists their concurrent properties without translating them into a Lean proposition.

The output directory holds:

- `Gen/<module|package>.lean` for each translated module or package;
- `ir/<module|package>.json`, the module or package as parsed, before lowering,
  with its parameters left as names (for inspection; nothing reads it back);
- `sourcemap.json`: for each generated Lean definition, the SystemVerilog location it was
  translated from (for tracing a Lean goal back to the RTL; nothing reads it back);
- `manifest.json`: the inputs and their SHA-256, the hash of the semantics and the toolchain,
  modules, parameters, properties, obligations, objectives and the hashes of the outputs;
- `diagnostics.json` (see [`diagnostics.py`](api/diagnostics.md)).

A failed translation writes only the diagnostics, with the location of the first construct it
cannot translate, and exits with 1.
