# sv2lean

sv2lean translates SystemVerilog modules into Lean programs and propositions to prove,
with their parameters left free: a module becomes a family of programs indexed by its
parameters, so a proof covers every legal parameter value at once.

The following table gives an overview of the contents of this documentation:

| Page | What it describes |
|---|---|
| [Usage](usage.md) | Installing sv2lean, and running a translation from the command line |
| [Translation](translation.md) | How a SystemVerilog module becomes a Lean program, worked through an example |
| [Verification](verification.md) | How SystemVerilog assumptions and assertions are turned into a Lean proposition |
| [Supported subset](subset.md) | The currently supported subset of SystemVerilog constructs |
| [Architecture](architecture.md) | How sv2lean is built |
| [Tests](tests.md) | The unit, regression and validation tests, and how to run them |
| [Documentation](documentation.md) | How this site is built |
| Reference | The API of each Python module, generated from its docstrings |
