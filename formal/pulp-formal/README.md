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

**Spec.** The golden reference, reviewed by a person. It has the same parameters as the
DUT, and takes one of three forms, chosen by `spec_kind` in the scope:

- `executable` (the default): a functional model of the DUT, with the same ports. It must define every output bit for every input.
- `properties`: a predicate that checks an output. Its inputs are all ports of the DUT,
  inputs and outputs alike, and its single output `holds_o` is set when the values on the
  output ports of the DUT are correct for the values on its input ports. It suits IPs whose
  outputs are easier to check than to compute, e.g. an inverse: the spec of a
  Gray-to-binary converter holds when the Gray code of its output `z_o` is its input `a_i`.
  It must be complete: for every input, exactly one output satisfies it.
- `rtl`: the RTL of the DUT is its own spec, with no separate spec module. Nothing is
  proven against it: it is only checked to be a valid spec.

**Choosing a spec.** A separate spec is worth having when it is a useful abstraction of the
DUT, simpler than the RTL or different from it, e.g. a loop where the RTL is a tree, or a
check where the RTL computes; or when the RTL should be free to change while its behaviour
does not. Otherwise it only restates the RTL, and the proof shows little. In particular, an IP that is a trivial
composition of verified IPs needs no separate spec, and can be its own spec instead.

Specs compose by these rules, which the runner does not enforce; reviewers do:

- A separate spec instantiates only other separate specs, never RTL, not even the RTL of
  an IP that is its own spec. Otherwise a change to that RTL would silently change what the
  spec means.
- RTL composed of other IPs may itself be its own spec. Its submodules should have
  separate specs and be verified for the configurations it uses, so that a change to their
  behaviour shows as a change to their specs.

**Scope** (e.g. `scope.yaml`). It fixes the parameter values to prove:

```yaml
spec_kind: properties  # optional: executable (the default), properties or rtl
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
such a file. Both DUT and spec top modules are read from the same list. An RTL-as-spec DUT
is its own spec module, so `--spec` cannot name another.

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
| `interface` | The spec has the ports its kind requires (name, direction, width): those of the DUT, or for a property spec those of the DUT as inputs plus `holds_o`, so no output goes unchecked |
| `fragment` | Neither design has state or formal cells, so a single proof step covers every input |
| `spec.determinism` | Every spec output is defined for every input: two copies of the spec, whose undefined and undriven bits are resolved independently, agree on every input |
| `spec.uniqueness` | Property specs only: at most one output satisfies the spec for each input. SymbiYosys proves that any two outputs that both satisfy it, for the same input, are equal |
| `spec.totality` | Property specs only: at least one output satisfies the spec for each input. The DUT is the witness: this holds when `conformance` is proven, and is `MISSING` otherwise |
| `conformance` | SymbiYosys proves, for every input, the DUT equal to an executable spec on every output, or a property spec to hold for the outputs of the DUT |

An RTL-as-spec IP has only the `fragment` and `spec.determinism` obligations, on its RTL:
it is its own spec, so there is no interface to match and nothing to prove it against.

Each proof runs SymbiYosys on a proof model: a design that instantiates the DUT, the spec
or both, leaves their inputs free, and has a single assertion, which states the theorem.
The runner builds every proof model, not a person: for an executable spec, Yosys compares
the outputs of DUT and spec (`miter -equiv`); for a property spec, a top module generated
from the elaborated ports of the DUT connects it to the spec. Every proof is run the same
way. After each run, the runner checks that SymbiYosys ran in `prove` mode, a complete
proof rather than a check of the first steps (`bmc`), and that the proof model, as
SymbiYosys prepared it, has exactly one assertion and no assumptions or state.

Uniqueness and totality together make a property spec complete. Uniqueness alone also
holds for a spec that no output satisfies; totality alone, for a spec that leaves an output
free. Since a combinational DUT has an output for every input, its conformance proof
establishes totality, and no separate witness is needed.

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
lists the reasons.

`--only PARAM=V1,V2` restricts a run to some configurations; the others are reported
`MISSING`, so the claim is at most `PARTIALLY_VERIFIED`.

## Reviewing changes to specs

A proof shows that the RTL meets its spec, never that the spec is right. So a change to an
existing spec needs a person to review it, as a change of function:

```sh
pulp-formal review <dut> --scope <scope.yaml> --base <rev> [--head <rev>] [--spec <module>]
            [--format text|github]
```

tells whether the changes from the merge base of `--base` and `--head` to `--head` need
such a review for the IP `<dut>`, given as for `prove`. Without `--head`, the changes are
those from the merge base of `--base` and `HEAD` to the working tree: committed, staged,
unstaged and untracked, but not ignored. Nothing is flagged for an IP without a spec at the
merge base: its spec is new, and reviewed as such. For the others:

| Change | Flagged when |
|---|---|
| Spec | The IP has a separate spec at either revision, and a file that declares the spec module (`--spec`, by default `<dut>_spec`) changes |
| Scope | The scope changes or is removed. A change of its `spec_kind` is reported as such |
| RTL-as-spec | The IP is its own spec at either revision, and a file that declares the DUT changes |

A scope that cannot be read counts as possibly of any kind. The RTL of an IP with a separate
spec is not flagged, as its proof checks it. No dependencies are tracked, so an IP with no
flagged change may still change meaning, e.g. through a spec that its spec instantiates, or a
package that it uses: the change is then flagged for the IP it belongs to, if any.

## Supported fragment

Only purely combinational IPs are supported, and every output is checked for every input. The scope schema rejects any other `fragment`, and
the `fragment` obligation reports designs with state as `UNSUPPORTED`. The proof
covers the listed configurations only; it is not a proof for all parameter values.

## Code

The runner decides what has been established, so its code is what a reviewer must trust.
It is split by the role each part plays in establishing a result, not by obligation. This
keeps each trusted part small and in one place:

- the proof models, which state what each proof proves. A proof model is the design that
  SymbiYosys proves: it instantiates the DUT, the spec or both, leaves their inputs free,
  and has a single assertion, the theorem. For example, the proof model of `conformance`
  for an executable spec feeds the same inputs to DUT and spec, and asserts that their
  outputs are equal;
- a single way to run and audit a proof, shared by all proofs;
- the rules that decide which obligations exist.

A proof gets its meaning from its proof model and its place in the gate, while the way it
is run and audited is the same for all.

| Module | Question it answers |
|---|---|
| `scope.py` | What is declared: loads and validates the scope, and expands its configurations |
| `checks.py` | Is the setup of a configuration valid? `interface`, `fragment` and `spec.determinism`, checked in one Yosys run that elaborates DUT and spec |
| `harness.py` | What exactly does each proof prove? Builds its proof model: the Yosys commands, the generated top modules, and the meaning of a pass or a counterexample. It reads and writes nothing |
| `proofs.py` | How is a proof run and audited? Wraps a proof model in a SymbiYosys configuration with fixed options, runs it, audits the run, and maps its result to a status. It knows nothing about individual obligations |
| `gate.py` | Which obligations does a spec require, in which order, and which are derived from others? |
| `report.py` | What was established: statuses, the claim, and the report |
| `review.py` | Which changes need manual functional review of a spec? Not part of a proof |
| `yosys.py` | What the runner knows about Yosys: the frontend command, cell types, netlist and RTLIL dumps, log messages |
| `util.py`, `cli.py` | Running tools; the command line |

A run of `prove` goes through them in this order:

1. `cli.py` reads the command line, and `scope.py` loads the scope.
2. `gate.py` derives the obligations of every configuration from the scope, and runs the
   configurations in parallel.
3. For each configuration, `checks.py` checks the setup. The proofs run only if all its
   checks are proven; otherwise they are reported `MISSING`.
4. For each proof, `harness.py` builds the proof model, and `proofs.py` runs and audits it.
5. `gate.py` derives `spec.totality` from `conformance`, and `report.py` computes the claim
   and writes the report.

Where each obligation is decided:

| Obligation | Decided in | How |
|---|---|---|
| `interface` | `checks.py` (`expected_spec_ports`) | The ports of the elaborated spec are compared with those its kind requires for the DUT |
| `fragment` | `checks.py` | The cells of the elaborated DUT and spec are inspected |
| `spec.determinism` | `checks.py` | Yosys `sat` on two copies of the spec |
| `conformance` | `harness.py` (`executable_conformance`, `property_conformance`) | A proof, run by `proofs.py` |
| `spec.uniqueness` | `harness.py` (`uniqueness`) | A proof, run by `proofs.py` |
| `spec.totality` | `gate.py` (`totality`) | Derived from `conformance`, with the DUT as witness |

To add a proof, write its proof model in `harness.py`, and add it to the obligations of a spec
kind and to `run_job` in `gate.py`; `proofs.py` does not change.

## Tests

```sh
pytest
```

The tests use their own fixture IP (`tests/fixtures/lzc`), with an executable and a
property spec. They check that the runner proves a correct design against either, and
rejects faulty designs, faulty or incomplete specs, property specs that allow several
outputs or none for some input, undeclared outputs, state, dropped assertions, added
assumptions, and bounded runs.
