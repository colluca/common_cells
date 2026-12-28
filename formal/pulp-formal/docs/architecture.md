# Architecture

pulp-formal separates *what* to prove from *how* to prove it.
The two sides meet at the [harnesses](obligations.md#harnesses), which are the same for every tool:

- **What to prove:** [`gate`](api/gate.md) derives the list of obligations from the scope, and [`harnesses`](api/harnesses.md) builds a harness for each obligation that needs a proof, from the declarations of the DUT and the spec.
- **How to prove it:** a [backend](api/backends.md) runs its tool on the harnesses, and returns a status for each. All backends implement the same interface, so supporting a new tool means writing a new backend, not new harnesses.

<!-- An <object>, not an image, so that the links in the figure work. Its paths are relative to
     the URL of this page on the site, architecture/. -->
<object data="../assets/architecture.svg" type="image/svg+xml" style="width: 100%">
  <img src="../assets/architecture.svg" alt="What to prove, the same for every tool: gate gives the obligations to harnesses, which builds the harnesses. How to prove it, one backend per tool: the chosen backend proves the harnesses and returns the results to gate, which passes them on to report.">
</object>

A run of [`prove`](usage.md#prove) goes through the following steps:

1. [`cli`](api/cli.md) reads the command line, and [`scope`](api/scope.md) parses the scope file.
2. [`gate`](api/gate.md) derives the [obligations](obligations.md#obligations) from the scope, and prepares a [harness](obligations.md#harnesses) for each one that needs a proof.
   It calls [`source`](api/source.md) to read the declarations of the DUT and the spec, passes them to [`harnesses`](api/harnesses.md), which builds the harness, and writes the result to the build directory.
   This is done only once, as all configurations share the same harnesses.
3. [`gate`](api/gate.md) runs one job per configuration.
   For each job, [`frontend`](api/frontend.md) finds the modules instantiated inside the spec, [`bind`](api/bind.md) binds their specs to them, and [`frontend`](api/frontend.md) reads the design and decides [`interface` and `fragment`](obligations.md#obligations).
4. The [backend](api/backends.md) proves the obligations defined by the harnesses.
5. [`gate`](api/gate.md) collects the results of all jobs, and [`report`](api/report.md) derives the claim from them and writes the report.

<!-- An <object>, not an image, so that the links in the figure work. Its paths are relative to
     the URL of this page on the site, architecture/. -->
<object data="../assets/prove-steps.svg" type="image/svg+xml" style="width: 100%">
  <img src="../assets/prove-steps.svg" alt="The steps of a run. Once per run: cli reads the command line, scope parses the scope file, and gate derives the obligations, gets the declarations of the DUT and the spec from source, and the harnesses from harnesses. Once per configuration, with these harnesses: frontend finds the modules in the spec, bind binds their specs, frontend reads the design and decides interface and fragment, and the backend proves the checks of the spec and the proofs. The results go back to gate, which passes them on to report, which derives the claim and writes the report.">
</object>

The following table lists all modules:

<div class="nowrap-1" markdown>

| Module | Function |
|---|---|
| [`cli`](api/cli.md) | Implements the command line interface |
| [`scope`](api/scope.md) | Loads and validates the scope, and expands its configurations |
| [`gate`](api/gate.md) | Derives the obligations that a spec requires, and runs the jobs that decide them |
| [`source`](api/source.md) | Reads how the DUT and the spec are declared: their parameters, ports and port types as written in the sources, parsed by slang without elaboration. The harnesses copy these declarations into their generated top |
| [`harnesses`](api/harnesses.md) | Builds the harness of each check and proof: the generated top module, the role of each property, and the meaning of a pass or a failure. It needs only the declarations of the DUT and the spec, so it builds each harness once, for all configurations. It reads and writes no files |
| [`frontend`](api/frontend.md) | Reads the design with the slang frontend: the modules inside the spec, and the ports, state and properties of the DUT and of the spec, with the specs of its submodules bound. Decides [`interface`](obligations.md#obligations) and [`fragment`](obligations.md#obligations) on it. With free parameters ([`sv2lean`](api/lean_backend.md) backend), it elaborates nothing: it reads the design from the source declarations instead (`declare`), and decides [`interface`](obligations.md#obligations) on those (`free_interface`) |
| [`bind`](api/bind.md) | Finds the submodules of the spec that have specs of their own in the file list, and writes the `bind` statements that bind them |
| [`backends`](api/backends.md) | Defines the interface of a backend, and the registry of backends |
| [`yosys_backend`](api/yosys_backend.md) | Proves the harnesses with SymbiYosys, and maps the results to statuses |
| [`jasper_backend`](api/jasper_backend.md) | Proves the harnesses with Jasper, and maps the results to statuses |
| [`lean_backend`](api/lean_backend.md) | Translates the harnesses into Lean propositions with sv2lean, for free parameters |
| [`proof_admission`](api/proof_admission.md) | Decides which Lean theorems count: the proof passes static checks, builds from scratch against freshly generated propositions, proves exactly that proposition using only standard axioms, and leaves the trusted files unchanged |
| [`report`](api/report.md) | Defines the statuses, derives the claim, and writes the report |
| [`slang`](api/slang.md) | Interfaces with the slang frontend: its file lists, commands, AST and netlists |
| [`util`](api/util.md) | Runs external tools |
| [`manifest`](api/manifest.md) | Loads the manifest given with `--manifest`, which lists the IPs that a run covers |
| [`review`](api/review.md) | Flags the changes to a spec that need manual functional review. Not part of a proof |
| [`status`](api/status.md) | Tabulates the status of every IP, from the reports of earlier runs. Not part of a proof |
| [`plot`](api/plot.md) | Draws the charts of [`status`](api/status.md). Not part of a proof |

</div>

Where each [obligation](obligations.md) is decided:

<div class="nowrap-1" markdown>

| Obligation | Decided in | How |
|---|---|---|
| [`interface`](obligations.md#obligations) | [`frontend`](api/frontend.md) | The ports of the spec are compared with those its kind requires for the DUT |
| [`fragment`](obligations.md#obligations) | [`frontend`](api/frontend.md) | The state and properties of the DUT and spec are inspected |
| [`spec.domain_determinism`](obligations.md#specdomain_determinism) | [`harnesses`](api/harnesses.md) | A proof, on two copies of the spec |
| [`spec.determinism`](obligations.md#specdeterminism) | [`harnesses`](api/harnesses.md) | A proof, on two copies of the spec |
| [`spec.domain`](obligations.md#specdomain) | [`harnesses`](api/harnesses.md) | A cover of the assumptions of the spec, which read no output of the DUT |
| [`conformance`](obligations.md#conformance) | [`harnesses`](api/harnesses.md) | A proof |
| [`spec.uniqueness`](obligations.md#specuniqueness) | [`harnesses`](api/harnesses.md) | A proof |
| [`spec.totality`](obligations.md#spectotality) | [`gate`](api/gate.md) | Derived from [`conformance`](obligations.md#conformance), with the DUT as witness |

</div>
