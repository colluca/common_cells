# pulp-formal

pulp-formal is a formal verification tool for SystemVerilog IPs.

You describe what an IP should do in a [spec](specs.md), and which configurations to check in a [scope](scopes.md) file.
pulp-formal defines the [obligations](obligations.md#obligations) required to verify the IP against its spec, builds the [harnesses](obligations.md#harnesses) to run them using third-party formal verification tools ([backends](backends.md)), and reports whether all checks and obligations are satisfied.

<!-- An <object>, not an image, so that the links in the figure work. -->
<object data="assets/overview.svg" type="image/svg+xml" style="width: 100%">
  <img src="assets/overview.svg" alt="An IP's RTL, spec and scope go into pulp-formal, which builds the harnesses, has third-party formal tools prove them, and reports what is proven">
</object>

Formal tools such as SymbiYosys and Jasper prove the properties you write, in a harness you also write.
A set of assertions that misses a case passes just like a complete one.
Some commercial tools can measure how complete a set of properties is, with dedicated apps such as Jasper's coverage app or Siemens' GapFree checker, but open-source tools require you to build such checks yourself, for every IP.

pulp-formal does both for you, the same way for every IP, and for every tool.
You provide a standalone spec, and pulp-formal automatically builds both the harnesses to verify the IP against the spec and to check that the spec itself is well formed and complete.
It keeps a clear separation of concerns between *what* to prove, which it defines, and *how* to prove it, which it delegates to third-party proof engines.
As such, it provides an open-source, tool-independent entry point and methodology for formal verification.

## Contents

The following table gives an overview of the contents of this documentation:

| Page | What it describes |
|---|---|
| [Usage](usage.md) | Installing pulp-formal, and verifying IPs from the command line |
| [Specifications](specs.md) | Why an IP has a spec, its two forms, its input domain and its care masks |
| [Composition](composition.md) | How the specs of the IPs inside an IP are used, and how specs compose |
| [Scopes](scopes.md) | Which configurations of an IP to prove |
| [Obligations and report](obligations.md) | What statements pulp-formal proves about the DUT and the spec, and how it reports the results |
| [Backends](backends.md) | The tools that prove the obligations |
| [Lean proofs](lean.md) | Proving an IP for every parameter value, with Lean proofs |
| [Status of all IPs](status.md) | The verification status of every IP of a package |
| [Reviewing changes to specs](review.md) | Which changes need a person to review a spec |
| [Architecture](architecture.md) | How pulp-formal is built, and where each obligation is decided |
| [Tests](tests.md) | The tests, and how to run them |
| [Documentation](documentation.md) | How this site is built |
| Reference | The API of each Python module, generated from its docstrings |
