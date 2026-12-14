# pulp-formal

A fail-closed formal verification runner and acceptance gate for PULP IPs.

An IP is checked against a single canonical specification, and the runner, not the
person or agent writing the proof, decides what has been established and reports it.
The runner derives every obligation from a reviewed scope file, builds the proof
itself, and computes the overall claim. A missing, unsupported or inconclusive result never
counts as a proof.

## Requirements

- [Yosys](https://github.com/YosysHQ/yosys) with the
  [yosys-slang](https://github.com/povik/yosys-slang) plugin, and
  [SymbiYosys](https://github.com/YosysHQ/sby).

## Describing an IP

Each IP has a spec, a scope, and a file list of its sources.

**Spec.** The golden reference, reviewed by a person. It has the same parameters as the
DUT, and takes one of three forms, chosen by `spec_kind` in the scope:

- `executable` (the default): a functional model of the DUT, with the same ports. It must
  define every output bit for every input in its domain.
- `properties`: a module whose inputs are all ports of the DUT, inputs and outputs alike,
  with no outputs, and whose assertions hold when the values on the output ports of the DUT
  are correct for the values on its input ports. It suits IPs whose outputs are easier to
  check than to compute, e.g. an inverse: the spec of a Gray-to-binary converter asserts
  that the Gray code of its output `z_o` is its input `a_i`. It must be complete: for every
  input in its domain, exactly one output satisfies its assertions.
- `rtl`: the RTL of the DUT is its own spec, with no separate spec module. Nothing is
  proven against it: it is only checked to be a valid spec.

**Input domain.** The assumptions of the spec module itself define its input domain, the
inputs for which the spec defines the behaviour of the DUT. Every proof covers the inputs in
the domain only. Without assumptions, every input is in the domain. The domain is part of the
spec, reviewed as such:

```systemverilog
always_comb begin
  legal_sel: assume (sel_i < NumOut);       // the domain
  picked:    assert (z_o == d_i[sel_i]);    // a property spec's assertion
end
```

The assumptions of a property spec may depend on the inputs of the DUT only, never on its
outputs, which they would constrain instead. Every other assumption is a requirement on the
design around it, so pulp-formal turns it into an assertion, and proves it: an assumption in
an instance inside the spec, in the RTL of the DUT or of an instance inside it, or in the spec
of such an instance. No internal domain is ever assumed. An RTL-as-spec DUT is its own spec,
so the assumptions of its top module are its domain.

**Properties.** Specs state immediate assertions and assumptions, e.g. in an `always_comb`
block, which are checked in every state. Concurrent ones need a clock, which a combinational
IP does not have. A spec may not state cover statements, or properties with a clock. A
property in an `initial` block is a parameter check: the frontend refuses one that reads a
signal, so its condition is a constant, checked like any other property. The frontend
refuses temporal operators (`|->`, `##`, `$past`, ...), and drops `final` blocks without a
warning, so their properties are never checked. The frontend defines `SYNTHESIS`, so
properties that it hides, e.g. those of assertion macros, are not read. A
property in a loop has no label, as the frontend fails on a label that the loop repeats.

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

**Composition.** The runner checks that the DUT uses the IPs inside it within their domains.
A module `X` has a spec if the file list lists a file named `X_spec.sv`, which declares the
module `X_spec`. The runner binds it to every instance of `X` inside the DUT with a generated
`bind` statement, which forwards its parameters from the instance by name. A property spec is
connected to every port of the instance, so its assertions are proven in the context of the
DUT too; an executable spec to its inputs only, as its outputs would drive those of the
instance, so it contributes its domain alone.

**Scope** (e.g. `scope.yaml`). It fixes the parameter values to prove:

```yaml
spec_kind: properties  # optional: executable (the default), properties or rtl
parameters:  # an inclusive range, or a list
  Width: {range: [1, 64]}
  Mode: [A, B]
```

Every combination of parameter values is one configuration. Unknown keys are an
error, so no part of the scope is silently ignored.

`parameters` is optional. A parameter that is not listed keeps its default value, and a
scope without parameters, e.g. for an IP that has none, has a single configuration, named
`default`. pulp-formal does not check that every parameter of the DUT is listed, so a
reviewer must: one that is left out is proven at its default value only.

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
pulp-formal prove --manifest <manifest.yaml> --flist <file list> [--builddir build] [--jobs N]
```

`<dut>` is the DUT module, and also names the build directory. The spec module is
`--spec`, by default `<dut>_spec`. The Yosys and SymbiYosys commands come from
`--yosys` and `--sby`, or the `YOSYS` and `SBY` environment variables.

**Several IPs.** `--manifest <manifest.yaml>`, in place of `<dut>`, `--scope` and `--spec`,
runs `prove` or `review` on every IP that the manifest lists, in its order:

```yaml
ips:
  - dut: cc_lzc               # as <dut>
    scope: cc_lzc/scope.yaml  # as --scope, relative to the manifest
    spec: cc_lzc_spec         # optional, as --spec
```

Unknown keys and duplicate DUTs are errors. Every other option applies to every IP.

## Status of all IPs

```sh
pulp-formal status --manifest <manifest.yaml> --flist <file list> [--builddir build]
                   [--plot <file>]
```

prints the verification status of every IP of a package, from the reports that an earlier
`prove` wrote in `--builddir`. It proves nothing, and always succeeds. The IPs are the files
`<module>.sv` that the file list holds, except packages (`*_pkg`) and interfaces (`*_intf`),
and the DUTs of the manifest. For the package's own sources, without dependencies, use
`bender script flist-plus -n`. Each IP has one row, ordered by kind of spec, then by IP,
with the IPs without a spec last:

| Column | Holds |
|---|---|
| state | `no spec` if the manifest does not list the IP, `no report` if it has no report, otherwise the claim of its report |
| spec | The kind of its spec |
| one per obligation | Over all configurations: `PROVEN n/N`, or the worst other status and the number of configurations that have it, e.g. `FAILED 3/64`. `-` if the obligation does not apply |

Reports are shown as written: one older than the sources is not detected.

For every configuration, `prove` establishes:

| Obligation | Meaning |
|---|---|
| `interface` | The spec has the ports its kind requires (name, direction, width): those of the DUT, or for a property spec those of the DUT as inputs, so no output goes unchecked |
| `fragment` | Neither design has state, so a single proof step covers every input. Their only formal statements are assertions and assumptions, immediate or in `initial` blocks, never clocked |
| `spec.determinism` | The spec is defined on its domain: two copies of the spec, whose undefined and undriven bits are resolved independently, agree on the domain, and within it on every output and property |
| `spec.domain` | The domain is not empty, and the assumptions of a property spec do not depend on the outputs of the DUT |
| `spec.uniqueness` | Property specs only: at most one output satisfies the spec for each input in the domain. SymbiYosys proves that any two outputs that both satisfy its assertions, for the same input, are equal |
| `spec.totality` | Property specs only: at least one output satisfies the spec for each input in the domain. The DUT is the witness: this holds when `conformance` is proven, and is `MISSING` otherwise |
| `conformance` | SymbiYosys proves, for every input in the domain, the DUT equal to an executable spec on every output, or every assertion of a property spec to hold for the outputs of the DUT |
| `composition` | SymbiYosys proves, for every input in the domain, every property inside the DUT: the specs bound to its submodules, with their assumptions as assertions, and any assumption or assertion in its RTL. It is proven at once if there is none |

An RTL-as-spec IP has only the `fragment`, `spec.determinism`, `spec.domain` and
`composition` obligations, on its RTL: it is its own spec, so there is no interface to match
and nothing to prove it against.

Each proof runs SymbiYosys on a proof model: a design that instantiates the DUT, the spec
or both, leaves their inputs free, assumes the domain, and asserts the theorem. The runner
builds every proof model, not a person, from the netlists that the checks used: the DUT, with
the specs of its submodules bound, and the spec, both elaborated once per configuration.
For an executable spec, Yosys compares the outputs of DUT and spec (`miter -equiv`); for a
property spec, a top module generated from the elaborated ports of the DUT connects it to the
spec. Yosys changes the role of properties (`chformal`), never when or under which condition
they are checked. Every proof is run the same way, as a complete proof (SymbiYosys `prove`
mode), not a check of the first steps.

Uniqueness and totality together make a property spec complete. Uniqueness alone also
holds for a spec that no output satisfies; totality alone, for a spec that leaves an output
free. Since a combinational DUT has an output for every input, its conformance proof
establishes totality, and no separate witness is needed.

`prove` writes `<builddir>/<ip>/report.json`, even if the scope cannot be loaded. It holds
the status of every obligation, the tool versions, the parameter values, and the configurations
proven. A report describes one run: to
know the current status, run `prove` again.

| Status | Meaning |
|---|---|
| `PROVEN` | Established by the method above |
| `FAILED` | Counterexample found (its trace is the evidence) |
| `TIMEOUT`, `UNKNOWN` | The tool did not decide |
| `UNSUPPORTED` | Outside the fragment this runner can check soundly |
| `ERROR` | Invalid run or tool failure |
| `MISSING` | Expected but not run |

The claim is `VERIFIED_FOR_DECLARED_CONFIGURATIONS` only if every declared
obligation is proven. If only some configurations are fully proven it is
`PARTIALLY_VERIFIED`, otherwise `UNVERIFIED`. The report lists the reasons.

## Reviewing changes to specs

A proof shows that the RTL meets its spec, never that the spec is right. So a change to an
existing spec needs a person to review it, as a change of function:

```sh
pulp-formal review <dut> --scope <scope.yaml> --base <rev> [--head <rev>] [--spec <module>]
            [--format text|github]
pulp-formal review --manifest <manifest.yaml> --base <rev> [--head <rev>] [--format text|github]
```

tells whether the changes from the merge base of `--base` and `--head` to `--head` need
such a review for the IP `<dut>`, given as for `prove`. Without `--head`, the changes are
those from the merge base of `--base` and `HEAD` to the working tree: committed, staged,
unstaged and untracked, but not ignored. Nothing is flagged for an IP without a spec at the
merge base: its spec is new, and reviewed as such. For the others:

| Change | Flagged when |
|---|---|
| Spec | The IP has a separate spec at either revision, and the file named after the spec module (`--spec`, by default `<dut>_spec`), `<spec>.sv`, changes, wherever it is. This includes its domain |
| Scope | The scope changes or is removed. A change of its `spec_kind` is reported as such |
| RTL-as-spec | The IP is its own spec at either revision, and the file named after the DUT, `<dut>.sv`, changes, wherever it is. This includes its domain |

A scope that cannot be read counts as possibly of any kind. The RTL of an IP with a separate
spec is not flagged, as its proof checks it. No dependencies are tracked, so an IP with no
flagged change may still change meaning, e.g. through a spec that its spec instantiates, or a
package that it uses: the change is then flagged for the IP it belongs to, if any.

## Supported fragment

Only purely combinational IPs are supported, and every output is checked for every input in
the domain. The scope schema rejects any other `fragment`, and the `fragment` obligation
reports designs with state, and properties that need it, as `UNSUPPORTED`. The proof covers
the listed configurations only; it is not a proof for all parameter values.

## Code

The runner decides what has been established, so its code is what a reviewer must trust.
It is split by the role each part plays in establishing a result, not by obligation. This
keeps each trusted part small and in one place:

- the proof models, which state what each proof proves. A proof model is the design that
  SymbiYosys proves: it instantiates the DUT, the spec or both, leaves their inputs free,
  assumes the domain, and asserts the theorem. For example, the proof model of
  `conformance` for an executable spec feeds the same inputs to DUT and spec, and asserts
  that their outputs are equal;
- a single way to run a proof, shared by all proofs;
- the rules that decide which obligations exist.

A proof gets its meaning from its proof model and its place in the gate, while the way it
is run is the same for all.

| Module | Question it answers |
|---|---|
| `scope.py` | What is declared: loads and validates the scope, and expands its configurations |
| `elaboration.py` | What does the elaborated design look like? Reads slang's AST of the DUT, for the modules instantiated inside it, and of other modules, such as their specs. Then elaborates and saves the netlists of the DUT, with the specs of its submodules bound, and of the spec |
| `bind.py` | Which submodules of the DUT have specs, and how are they bound to them? Finds the specs in the file list, and writes the `bind` statements |
| `checks.py` | Is the setup of a configuration valid? `interface`, `fragment`, `spec.determinism` and `spec.domain`, decided on the saved netlists: the first two in Python, the others with Yosys `sat` on the saved spec |
| `harness.py` | What exactly does each proof prove? Builds its proof model from the saved netlists: the Yosys commands, which properties it assumes and asserts, the generated top modules, and the meaning of a pass or a counterexample. It reads and writes nothing |
| `proofs.py` | How is a proof run? Wraps a proof model in a SymbiYosys configuration with fixed options, runs it, and maps its result to a status. It knows nothing about individual obligations |
| `gate.py` | Which obligations does a spec require, in which order, and which are derived from others? |
| `report.py` | What was established: statuses, the claim, and the report |
| `review.py` | Which changes need manual functional review of a spec? Not part of a proof |
| `manifest.py` | Which IPs does a run cover? Loads the manifest of `--manifest` |
| `status.py` | What is the status of every IP? Tabulates the reports of earlier runs. Not part of a proof |
| `yosys.py` | What the runner knows about Yosys and its slang frontend: the frontend commands, the AST, cell types, netlist and RTLIL dumps, log messages |
| `util.py`, `cli.py` | Running tools; the command line |

A run of `prove` goes through them in this order:

1. `cli.py` reads the command line, and `scope.py` loads the scope.
2. `gate.py` derives the obligations of every configuration from the scope, and runs the
   configurations in parallel.
3. For each configuration, `elaboration.py` finds the modules instantiated inside the DUT,
   `bind.py` binds their specs to them, and `elaboration.py` saves the netlists of the DUT and
   of the spec. `checks.py` checks the setup on them. The proofs run only if all its checks
   are proven; otherwise they are reported `MISSING`.
4. For each proof, `harness.py` builds the proof model, and `proofs.py` runs it.
5. `gate.py` derives `spec.totality` from `conformance`, and `report.py` computes the claim
   and writes the report.

Where each obligation is decided:

| Obligation | Decided in | How |
|---|---|---|
| `interface` | `checks.py` (`expected_spec_ports`) | The ports of the elaborated spec are compared with those its kind requires for the DUT |
| `fragment` | `checks.py` | The cells of the elaborated DUT and spec are inspected |
| `spec.determinism` | `checks.py` | Yosys `sat` on two copies of the spec |
| `spec.domain` | `checks.py` | Yosys `sat` on the assumptions of the spec, and the cone of the outputs of the DUT |
| `conformance` | `harness.py` (`executable_conformance`, `property_conformance`) | A proof, run by `proofs.py` |
| `composition` | `harness.py` (`composition`), `gate.py` | A proof, run by `proofs.py`, unless there is nothing to prove |
| `spec.uniqueness` | `harness.py` (`uniqueness`) | A proof, run by `proofs.py` |
| `spec.totality` | `gate.py` (`totality`) | Derived from `conformance`, with the DUT as witness |

To add a proof, write its proof model in `harness.py`, and add it to the obligations of a spec
kind and to `run_job` in `gate.py`; `proofs.py` does not change.

## Tests

```sh
pytest
```

The tests use their own fixture IPs: `tests/fixtures/lzc`, with an executable and a property
spec, and `tests/fixtures/pick`, an IP with a domain and an IP that instantiates it twice.
They check that the runner proves correct designs, and rejects faulty designs, faulty or
incomplete specs, property specs that allow several outputs or none for some input in their
domain, undefined or empty domains, domains on outputs, instances used outside their
domains, assumptions outside the spec, unsupported properties, undeclared outputs, and
state.
