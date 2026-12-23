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
  [SymbiYosys](https://github.com/YosysHQ/sby), for the `yosys` backend. Every backend
  reads the design with the slang frontend, which runs in Yosys.
- Cadence Jasper, for the `jasper` backend, which also checks sequential IPs.
- For the `lean` backend: [sv2lean](../sv2lean), which `make -C formal` installs with uv,
  and Lake from [elan](https://github.com/leanprover/elan), with
  sv2lean's Lean package built once (`cd formal/sv2lean/lean && lake build`).

## Backends

The obligations, statuses and claim are the same for every backend. So is the design: the
slang frontend reads it, and decides `interface` and `fragment` on it. A backend proves the
other obligations.

- `yosys` (the default): Yosys with the slang frontend, and SymbiYosys. Combinational IPs
  only: `prove` skips the others.
- `jasper`: Cadence Jasper, for combinational and sequential IPs, with full SVA support.
- `lean`: proofs in Lean, for **every value of the parameters** of their declared SV types, instead of the values
  of the scope's grid, which it does not use. sv2lean translates the same models into Lean
  and their objectives into propositions (`prepare`); the proofs are written by a person or an agent and checked in under `lean_proofs/` next to the scope; `prove` checks them.
  It reads the declarations, never an elaboration at a value, and decides `interface` and
  `fragment` on them.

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

**Input domain.** The assumptions in the spec, including those of the instances inside it,
define its input domain, the inputs for which the spec defines the behaviour of the DUT.
Every proof covers the inputs in the domain only. Without assumptions, every input is in the
domain. The domain is part of the spec, reviewed as such:

```systemverilog
always_comb begin
  legal_sel: assume (sel_i < NumOut);       // the domain
  picked:    assert (z_o == d_i[sel_i]);    // a property spec's assertion
end
```

The assumptions of a property spec may depend on the inputs of the DUT only, never on its
outputs, which they would constrain instead.

**Care masks.** A separate spec may leave bits of an output unspecified with a care mask: an
output `<out>_care` of the spec, as wide as the output `<out>` of the DUT, set for the bits
of `<out>` that are cared. An output without one is cared everywhere. The bits that are not
cared are neither checked nor determined, e.g. the data of an empty FIFO, or an output with
a synchronous reset in a cycle with reset asserted:

```systemverilog
assign data_o_care = {DataWidth{!empty_o}};
assign q_o_care    = {Width{rst_ni}};
```

A mask must itself be determined: in an executable spec, it depends on the inputs and the
state of the spec; a property spec may read the outputs of the DUT in it, but every output
that satisfies the spec must give the same mask.

The spec alone defines the domain: assumptions in the DUT should not narrow the domain. pulp-formal turns
them into assertions, requirements that the DUT must meet on the whole domain of its spec.
This applies to the assumptions in the RTL of the DUT, that of its submodules, and the specs bound to them (see
Composition). An RTL-as-spec DUT is its own spec, so the assumptions are not converted, since they define its domain.

**Properties.** Specs state assertions and assumptions: immediate ones, e.g. in an
`always_comb` block, and, for sequential IPs, also concurrent ones. A spec may not state
cover statements. Both backends define
`SYNTHESIS`, so properties that it hides, e.g. those of assertion macros, are not read.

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

**Composition.** The runner checks that a DUT with a separate spec uses the IPs inside it
within their domains; an RTL-as-spec DUT takes their domains into its own.
A module `X` has a spec if the file list lists a file named `X_spec.sv`, which declares the
module `X_spec`. The runner binds it to every instance of `X` inside the DUT with a generated
`bind` statement, which forwards its parameters from the instance by name; a type parameter,
which slang cannot forward by name, as the type of a port that the spec declares with it. A
property spec is connected to every port of the instance, so its assertions are proven in the
context of the DUT too; an executable spec to its inputs only, as its outputs would drive those
of the instance, so it contributes its domain alone.

**Scope** (e.g. `scope.yaml`). It fixes the parameter values to prove:

```yaml
spec_kind: properties  # optional: executable (the default), properties or rtl
parameters:  # an inclusive range, or a list
  Width: {range: [1, 64]}
  Mode: [A, B]
```

A sequential IP also has a clock and a reset (see [Supported fragment](#supported-fragment)).
They default to those of common_cells:

```yaml
fragment: sequential  # optional: combinational (the default) or sequential
clock: clk_i
reset: {port: rst_ni, active: low}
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
            [--backend yosys|jasper] [--builddir build] [--jobs N]
pulp-formal prove --manifest <manifest.yaml> --flist <file list> [--backend yosys|jasper]
            [--builddir build] [--jobs N]
```

`<dut>` is the DUT module, and also names the build directory. The spec module is
`--spec`, by default `<dut>_spec`. `--backend` chooses the [backend](#backends): `yosys`
or `jasper`, by default the `PULP_FORMAL_BACKEND` environment variable, or `yosys`. The
Yosys, SymbiYosys and Jasper commands come from `--yosys`, `--sby` and `--jasper`, or the
`YOSYS`, `SBY` and `JASPER` environment variables.

An IP whose `fragment` the backend does not check is skipped: `prove` says so, writes no
report, leaving that of another backend in place, and does not fail.

**Lean, with free parameters.**

```sh
pulp-formal prepare <dut> --scope <scope.yaml> --flist <file list> [--sv2lean CMD] [--lake CMD]
pulp-formal prove <dut> --backend lean --scope <scope.yaml> --flist <file list>
            [--lean-proofs DIR] [--sv2lean CMD] [--lake CMD]
```

`prepare` generates the propositions of every obligation in a Lake workspace under
`<builddir>/<dut>/free/lean` and a scaffold of the proofs; it proves nothing (see
[Writing Lean proofs](#writing-lean-proofs)). `prove --backend lean`
regenerates the propositions from the current sources (to make sure the propositions are up-to-date with the sources) and additionally checks the proofs in `lean_proofs/Proofs.lean`
(or `--lean-proofs DIR`): a theorem is proved only if the kernel validates the proof and it contains only accepted axioms (`propext`, `Quot.sound` and `Classical.choice`). Its report, at `<builddir>/<dut>/report.json` as for every
backend, claims `VERIFIED_FOR_DECLARED_PARAMETER_DOMAIN` and lists the free parameters
and the parameter domain it covers. `make -C formal <ip>.lean_prove` and `<ip>.lean_prepare` do the
same with the formal file list.

**Several IPs.** `--manifest <manifest.yaml>`, in place of `<dut>`, `--scope` and `--spec`,
runs `prove` or `review` on every IP that the manifest lists, in its order:

```yaml
ips:
  - dut: cc_lzc               # as <dut>
    scope: cc_lzc/scope.yaml  # as --scope, relative to the manifest
    spec: cc_lzc_spec         # optional, as --spec
```

Unknown keys and duplicate DUTs are errors. Every other option applies to every IP.

### Writing Lean proofs

These steps apply to every IP; `<builddir>` is `--builddir`, `<lake>` is `--lake` (by default
`lake`), and `<scope dir>` is the directory of the IP's `scope.yaml`.

1. Run `pulp-formal prepare <dut> ...` (or `make -C formal <dut>.lean_prepare`). It writes:
   - `<builddir>/<dut>/free/lean/`: a Lake workspace with `Propositions.lean`, which defines one
     proposition per theorem to prove, and `Gen/`, the Lean translation of the sources, with the
     programs, readable lemmas and obligations the propositions refer to. Do not edit them: every
     run regenerates them.
   - `<builddir>/<dut>/free/sv2lean/manifest.json`: the sources, their hashes, the properties
     and their roles.
   - `<builddir>/<dut>/free/Proofs.scaffold.lean`: every theorem to prove,
     `theorem <t> : Propositions.<t>` in namespace `Proofs`, by `sorry`.
   - `<builddir>/<dut>/prepare_report.json`: the status of every obligation, `MISSING` once
     the propositions are built; if `prepare` fails, it says why.
2. Copy the scaffold to `<scope dir>/lean_proofs/Proofs.lean` and replace each `sorry` with a
   proof. Check it while writing:
   `cd <builddir>/<dut>/free/lean && <lake> env lean <scope dir>/lean_proofs/Proofs.lean`.
3. Run `pulp-formal prove <dut> --backend lean ...` (or `make -C formal <dut>.lean_prove`). It
   admits a theorem only if:
   - its type is the proposition, and the kernel accepts its proof;
   - it uses no axiom beyond `propext`, `Quot.sound` and `Classical.choice`, and no `sorry`
     or `native_decide`;
   - the module imports only `Propositions`, `Gen.*`, `SVCore*`, `ASIClib.*` and `Std*`.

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
| time | The wall-clock time of the `prove` run on the IP |

Reports are shown as written: one older than the sources is not detected.

For every configuration, `prove` establishes:

| Obligation | Meaning |
|---|---|
| `interface` | The spec has the ports its kind requires (name, direction, width): those of the DUT, or for a property spec those of the DUT as inputs, so no output goes unchecked. It may also have care masks |
| `fragment` | The designs are in the [supported fragment](#supported-fragment). Combinational: neither design has state, so a single proof step covers every input, and their properties are immediate or in `initial` blocks, never clocked. Sequential: the clock and reset of the scope are 1-bit inputs of the DUT. Both: their only formal statements are assertions and assumptions |
| `spec.domain_determinism` | The domain is well defined: two copies of the spec, whose undefined and undriven bits are resolved independently, agree on the domain; for a sequential spec, in every cycle, from independent initial states |
| `spec.determinism` | The spec is defined on its domain: two such copies agree on every output, on the bits that its care mask cares, and every property, on the inputs in the domain of both |
| `spec.domain` | The domain is not empty (for a sequential spec: some input is legal in cycle 0, with reset asserted), and the assumptions of a property spec do not depend on the outputs of the DUT |
| `spec.uniqueness` | Property specs only: at most one output satisfies the spec for each input in the domain. The backend proves that any two outputs that both satisfy its assertions, for the same input, give the same care masks and are equal on the bits that they care |
| `spec.totality` | Property specs only: at least one output satisfies the spec for each input in the domain. The DUT is the witness: this holds when `conformance` is proven, and is `MISSING` otherwise |
| `conformance` | The backend proves, for every input in the domain (in every cycle, for a sequential IP), the DUT equal to an executable spec on every output bit that it cares, or every assertion of a property spec to hold for the outputs of the DUT |
| `composition` | The backend proves, for every input in the domain, every assertion inside the DUT, in its RTL and in the specs bound to its submodules, and, unless the DUT is its own spec, every assumption there, as an assertion. It is proven at once if there is none |

An RTL-as-spec IP has only the `fragment`, `spec.domain_determinism`, `spec.determinism`,
`spec.domain` and `composition` obligations, on its RTL: it is its own spec, so there is no
interface to match and nothing to prove it against.

The checks of the spec and the proofs run on models, the same for every backend
(`models.py`). A model is a generated _top module_, which instantiates the DUT, the spec or
both with the parameter values of the configuration and leaves their inputs free, and a _role table_, which says which properties are assumed, asserted or dropped.
Its theorem is that the assumptions imply the assertions, or, for a cover, that some input satisfies the assumptions.
The runner builds every model, not a person. A backend changes the role of properties, never
when or under which condition they are checked, and runs every model as a complete proof,
not a check of the first steps.

Uniqueness and totality together make a property spec complete. Uniqueness alone also
holds for a spec that no output satisfies; totality alone, for a spec that leaves an output
free. Since a combinational DUT has an output for every input, its conformance proof
establishes totality, and no separate witness is needed.

`prove` writes `<builddir>/<ip>/report.json`, even if the scope cannot be loaded. It holds
the status of every obligation, the tool versions, the parameter values, the configurations
proven, and the wall-clock time of the run. A report describes one run: to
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
flagged change may still change meaning, e.g. through a spec that its spec instantiates or
that is bound to one of its submodules, or a package that it uses: the change is then flagged for the IP it belongs to, if any.

## Supported fragment

**Combinational** IPs (`fragment: combinational`, the default): neither design has state,
and every output is checked for every input in the domain. The `fragment` obligation reports
designs with state, and properties that need it, as `UNSUPPORTED`.

**Sequential** IPs (`fragment: sequential`, `jasper` backend only) have one clock and one
reset, given by the scope. Every register starts with an arbitrary value, reset is asserted
in cycle 0 and free afterwards, and every output is checked in every cycle. Proofs are
unbounded: a bounded result is `UNKNOWN`. The domain may depend on the state of the spec.

Every proof of the `yosys` and `jasper` backends covers only the configurations listed in the
scope, not every parameter value. A proof of the `lean` backend leaves the parameters free: it
holds for every value of their declared types that satisfies the parameter-only assumptions of
the canonical spec. Its report lists the free parameters with their types, and those
assumptions.

## Code

The runner decides what has been established, so its code is what a reviewer must trust.
It is split by the role each part plays in establishing a result, not by obligation. This
keeps each trusted part small and in one place:

- the models, which state what each check and proof proves, for every backend. For
  example, the model of `conformance` for an executable spec feeds the same inputs to DUT
  and spec, and asserts that their outputs are equal;
- a single way to run a model per backend, shared by all models;
- the rules that decide which obligations exist.

A proof gets its meaning from its model and its place in the gate, while the way it is run
is the same for all.

| Module | Question it answers |
|---|---|
| `scope.py` | What is declared: loads and validates the scope, and expands its configurations |
| `frontend.py` | What does the design look like? Reads it with the slang frontend: the modules inside the DUT, the ports, state, properties and packages of the DUT, with the specs of its submodules bound, and of the spec. Decides `interface` and `fragment` on it. With free parameters (`lean` backend), it elaborates nothing and reads the design from the source declarations instead (`declare`), and decides `interface` on those (`free_interface`) |
| `source.py` | How are the DUT and the spec declared? Their parameters, ports and port types as written in the sources, parsed by slang without elaboration. The models copy these declarations into their generated top, with the parameters set to a configuration or left free |
| `slang.py` | What the runner knows about the slang frontend: its file lists, commands, AST and netlists |
| `bind.py` | Which submodules of the DUT have specs, and how are they bound to them? Finds the specs in the file list, and writes the `bind` statements |
| `models.py` | What exactly does each check and proof prove? Builds its model: the generated top module, the role of each property, and the meaning of a pass or a failure. It reads and writes nothing |
| `backends.py` | Which tools prove the models? The interface of a backend, and the registry of backends |
| `yosys_backend.py`, `jasper_backend.py` | How a model is proven with SymbiYosys, or with Jasper, and how its result maps to a status |
| `lean_backend.py` | How the models are translated by sv2lean into Lean propositions, for free parameters |
| `proof_admission.py` | Which Lean theorems count: the proof passes static checks, builds from scratch against freshly generated propositions, proves exactly that proposition using only standard axioms, and leaves the trusted files unchanged |
| `gate.py` | Which obligations does a spec require, in which order, and which are derived from others? |
| `report.py` | What was established: statuses, the claim, and the report |
| `review.py` | Which changes need manual functional review of a spec? Not part of a proof |
| `manifest.py` | Which IPs does a run cover? Loads the manifest of `--manifest` |
| `status.py` | What is the status of every IP? Tabulates the reports of earlier runs. Not part of a proof |
| `util.py`, `cli.py` | Running tools; the command line |

A run of `prove` goes through them in this order:

1. `cli.py` reads the command line, and `scope.py` loads the scope.
2. `gate.py` derives the obligations of every configuration from the scope, and runs the
   configurations in parallel.
3. For each configuration, `frontend.py` finds the modules instantiated inside the DUT,
   `bind.py` binds their specs to them, and `frontend.py` reads the design and decides
   `interface` and `fragment`.
4. `models.py` builds the models of the checks of the spec and of the proofs, and the
   backend proves them. The proofs count only if every check is proven; otherwise they are
   reported `MISSING`.
5. `gate.py` derives `spec.totality` from `conformance`, and `report.py` computes the claim
   and writes the report.

Where each obligation is decided:

| Obligation | Decided in | How |
|---|---|---|
| `interface` | `frontend.py` (`expected_spec_ports`) | The ports of the spec are compared with those its kind requires for the DUT |
| `fragment` | `frontend.py` | The state and properties of the DUT and spec are inspected |
| `spec.domain_determinism` | `models.py` (`domain_determinism`) | A proof, on two copies of the spec |
| `spec.determinism` | `models.py` (`determinism`) | A proof, on two copies of the spec |
| `spec.domain` | `models.py` (`domain`) | A cover of the assumptions of the spec, which read no output of the DUT |
| `conformance` | `models.py` (`conformance`) | A proof |
| `composition` | `models.py` (`composition`), `gate.py` | A proof, unless there is nothing to prove |
| `spec.uniqueness` | `models.py` (`uniqueness`) | A proof |
| `spec.totality` | `gate.py` (`totality`) | Derived from `conformance`, with the DUT as witness |

To add a proof, write its model in `models.py`, and add it to the obligations of a spec kind
in `gate.py`.

## Tests

```sh
pytest [--backend jasper|lean]
```

Tests of one backend are marked `yosys_only`, `jasper_only` or `lean_only`, and are skipped
with the others. The fixture IPs have no Lean proofs, so with `--backend lean` the tests on
them are skipped, and the Lean tests run on `cc_binary_to_gray` and its checked-in proofs;
they need sv2lean on the path, Lake and sv2lean's built Lean package
(`make -C formal pulp_formal_test BACKEND=lean` provides all three).

The tests use their own fixture IPs, in `tests/fixtures/`. They check that the runner
proves correct designs, and rejects:

- faulty designs;
- faulty or incomplete specs;
- property specs that allow several outputs or none for some input in their domain;
- undefined or empty domains, and domains on outputs;
- instances used outside their domains;
- DUTs whose assumptions do not hold on the whole domain of their spec;
- unsupported properties;
- undeclared outputs, and malformed care masks;
- faults in bits that a care mask cares, and masks that hide outputs or are not determined;
- state in a combinational IP;
- for sequential IPs, faults that need the reset rule or unbounded proofs to be caught.
