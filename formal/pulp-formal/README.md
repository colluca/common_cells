# pulp-formal

A fail-closed formal verification runner and acceptance gate for PULP IPs.

An IP is checked against a single canonical specification, and the runner, not the
person or agent writing the proof, decides what has been established and reports it.
The runner derives every obligation from a reviewed scope file, builds the proof
itself, audits each finished run, and computes the overall claim. A missing,
unsupported, bounded, inconclusive or tampered result never counts as a proof.

## Requirements

- [Yosys](https://github.com/YosysHQ/yosys) with the
  [yosys-slang](https://github.com/povik/yosys-slang) plugin, and
  [SymbiYosys](https://github.com/YosysHQ/sby).

## Describing an IP

Each IP has a spec, a scope, and a file list of its sources.

**Spec.** An executable model with the same ports and parameters as the DUT, written
for clarity rather than efficiency. It must define every output bit for every input.
It is the golden reference, so it is reviewed by a person.

**Scope** (e.g. `scope.yaml`). It fixes the parameter values to prove:

```yaml
parameters:  # an inclusive range, or a list
  Width: {range: [1, 64]}
  Mode: [A, B]
```

Every combination of parameter values is one configuration. Unknown keys are an
error, so no part of the scope is silently ignored.

The scope format is defined by the JSON Schema
[`src/pulp_formal/scope.schema.json`](src/pulp_formal/scope.schema.json). Editors that support the YAML language server
validate and complete a scope while it is written if its first line points to the
schema:

```yaml
# yaml-language-server: $schema=<path or URL of scope.schema.json>
```

**File list.** The sources of the DUT and of the spec, as a slang command file. It
is passed unchanged to `read_slang -F`, so it may hold anything slang accepts there,
and relative paths are relative to the file list. `bender script flist-plus` writes
such a file. Both DUT and spec top modules are read from the same list.

## Running

```sh
pulp-formal prove <dut> --scope <scope.yaml> --flist <file list> [--spec <module>]
            [--builddir build] [--jobs N]
```

`<dut>` is the DUT module, and also names the build directory. The spec module is
`--spec`, by default `<dut>_spec`. The Yosys and SymbiYosys commands come from
`--yosys` and `--sby`, or the `YOSYS` and `SBY` environment variables.

For every configuration, `prove` establishes:

| Obligation | Meaning |
|---|---|
| `interface` | DUT and spec have identical ports (name, direction, width), so no output goes unchecked |
| `fragment` | Neither design has state or formal cells, so a single proof step covers every input |
| `spec.determinism` | Every spec output is defined for every input: two copies of the spec, whose undefined and undriven bits are resolved independently, agree on every input |
| `conformance` | SymbiYosys proves the DUT equal to the spec on every output for every input |

The conformance proof is built by Yosys (`miter -equiv`), not by hand. After each
run, the runner checks the proof mode, that the proved model has exactly one
assertion and no assumptions or state.

`prove` writes `<builddir>/<ip>/report.json`. It holds the status of every
obligation, the tool versions, the parameter values, and the configurations
proven. A report describes one run: to
know the current status, run `prove` again.

| Status | Meaning |
|---|---|
| `PROVEN` | Established by the method above |
| `FAILED` | Counterexample found (its trace is the evidence) |
| `BOUNDED` | Checked to a finite depth only |
| `TIMEOUT`, `UNKNOWN` | The tool did not decide |
| `UNSUPPORTED` | Outside the fragment this runner can check soundly |
| `ERROR` | Invalid run, tool failure, or run rejected by the audit |
| `MISSING` | Expected but not run |

The claim is `VERIFIED_FOR_DECLARED_CONFIGURATIONS` only if every declared
obligation is proven, on a full run. If only some configurations
are fully proven it is `PARTIALLY_VERIFIED`, otherwise `UNVERIFIED`. The report
lists the reasons. `prove` exits with 0 only for `VERIFIED_FOR_DECLARED_CONFIGURATIONS`.

`--only PARAM=V1,V2` restricts a run to some configurations; the others are reported
`MISSING`, so the claim is at most `PARTIALLY_VERIFIED`.

## Supported fragment

Only purely combinational IPs with an executable-model spec are supported, and every
output is compared for every input. The scope schema rejects any other `fragment`, and
the `fragment` obligation reports designs with state as `UNSUPPORTED`. The proof
covers the listed configurations only; it is not a proof for all parameter values.

## Tests

```sh
pytest
```

The tests use their own fixture IP (`tests/fixtures/lzc`). They check
that the runner proves a correct design, and rejects faulty designs, faulty or
incomplete specs, undeclared outputs, state, dropped assertions, added assumptions,
and bounded runs.
