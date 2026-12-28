# Architecture

The runner decides what has been established, so its code is what a reviewer must trust.
It is split by the role each part plays in establishing a result, not by obligation.
This keeps each trusted part small and in one place:

- the harnesses, which state what each check and proof proves, for every backend.
  For example, the harness of `conformance` for an executable spec feeds the same inputs to DUT and spec, and asserts that their outputs are equal;
- a single way to run a harness per backend, shared by all harnesses;
- the rules that decide which obligations exist.

A proof gets its meaning from its harness and its place in the gate, while the way it is run is the same for all.
Each module has a page in the Reference, which starts with an overview of what it provides.

| Module | Question it answers |
|---|---|
| [`scope`](api/scope.md) | What is declared: loads and validates the scope, and expands its configurations |
| [`frontend`](api/frontend.md) | What does the design look like? Reads it with the slang frontend: the modules inside the spec, and the ports, state and properties of the DUT and of the spec, with the specs of its submodules bound. Decides `interface` and `fragment` on it. With free parameters (`sv2lean` backend), it elaborates nothing and reads the design from the source declarations instead (`declare`), and decides `interface` on those (`free_interface`) |
| [`source`](api/source.md) | How are the DUT and the spec declared? Their parameters, ports and port types as written in the sources, parsed by slang without elaboration. The harnesses copy these declarations into their generated top |
| [`slang`](api/slang.md) | What the runner knows about the slang frontend: its file lists, commands, AST and netlists |
| [`bind`](api/bind.md) | Which submodules of the spec have specs of their own, and how are they bound to them? Finds the specs in the file list, and writes the `bind` statements |
| [`harnesses`](api/harnesses.md) | What exactly does each check and proof prove? Builds its harness: the generated top module, the role of each property, and the meaning of a pass or a failure. It needs only the declarations of the DUT and the spec, so it builds each harness once, for all configurations. It reads and writes nothing |
| [`backends`](api/backends.md) | Which tools prove the harnesses? The interface of a backend, and the registry of backends |
| [`yosys_backend`](api/yosys_backend.md), [`jasper_backend`](api/jasper_backend.md) | How a harness is proven with SymbiYosys, or with Jasper, and how its result maps to a status |
| [`lean_backend`](api/lean_backend.md) | How the harnesses are translated by sv2lean into Lean propositions, for free parameters |
| [`proof_admission`](api/proof_admission.md) | Which Lean theorems count: the proof passes static checks, builds from scratch against freshly generated propositions, proves exactly that proposition using only standard axioms, and leaves the trusted files unchanged |
| [`gate`](api/gate.md) | Which obligations does a spec require, in which order, and which are derived from others? |
| [`report`](api/report.md) | What was established: statuses, the claim, and the report |
| [`review`](api/review.md) | Which changes need manual functional review of a spec? Not part of a proof |
| [`manifest`](api/manifest.md) | Which IPs does a run cover? Loads the manifest of `--manifest` |
| [`status`](api/status.md), [`plot`](api/plot.md) | What is the status of every IP? Tabulates the reports of earlier runs, and draws their charts. Not part of a proof |
| [`util`](api/util.md), [`cli`](api/cli.md) | Running tools; the command line |

A run of `prove` goes through them in this order:

1. `cli` reads the command line, and `scope` loads the scope.
2. `gate` derives the obligations from the scope.
   `source` reads the declarations of the DUT and the spec, `harnesses` builds the harnesses from them, and `gate` writes them, once for all configurations.
3. `gate` runs the configurations in parallel.
   For each of them, `frontend` finds the modules instantiated inside the spec, `bind` binds their specs to them, and `frontend` reads the design and decides `interface` and `fragment`.
4. The backend proves the harnesses of the checks of the spec and of the proofs, with the parameter values of the configuration.
   The proofs count only if every check is proven; otherwise they are reported `MISSING`.
5. `gate` derives `spec.totality` from `conformance`, and `report` computes the claim and writes the report.

Where each [obligation](obligations.md) is decided:

| Obligation | Decided in | How |
|---|---|---|
| `interface` | `frontend` (`expected_spec_ports`) | The ports of the spec are compared with those its kind requires for the DUT |
| `fragment` | `frontend` | The state and properties of the DUT and spec are inspected |
| `spec.domain_determinism` | `harnesses` (`domain_determinism`) | A proof, on two copies of the spec |
| `spec.determinism` | `harnesses` (`determinism`) | A proof, on two copies of the spec |
| `spec.domain` | `harnesses` (`domain`) | A cover of the assumptions of the spec, which read no output of the DUT |
| `conformance` | `harnesses` (`conformance`) | A proof |
| `spec.uniqueness` | `harnesses` (`uniqueness`) | A proof |
| `spec.totality` | `gate` (`totality`) | Derived from `conformance`, with the DUT as witness |

To add a proof, write its harness in `harnesses`, and add it to the obligations of a spec kind in `gate`.
