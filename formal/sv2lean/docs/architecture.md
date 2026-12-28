# Architecture

`sv2lean` ([`cli`](api/cli.md)) runs a translation through the stages below, in
this order. Each stage is one Python module, whose page in the Reference starts with an
overview of what that stage provides.

| Stage | Module | From | To |
|---|---|---|---|
| Read | [`slang_source`](api/slang_source.md) | the sources, a command file (`-F`), defines | the AST of each module, and of each package that it uses |
| Represent | [`parametric_ir`](api/parametric_ir.md) | | the AST of a module or package, as written |
| Lower | [`lower`](api/lower.md) | the AST of a module or package | an SVCore program family, and its definitions |
| Print | [`svcore`](api/svcore.md) | SVCore terms | Lean text |
| Objectives | [`objectives`](api/objectives.md) | a lowered top module, an objective | the proposition `<kind>_objective` |
| Write | [`emit`](api/emit.md), [`manifest`](api/manifest.md) | the lowered modules | the [output directory](usage.md) |

Two principles hold throughout:

- **Nothing is elaborated.** Parameters stay names from the source to the Lean output: no stage
  evaluates a width, a bound or a loop count at a parameter value, defaults included.
- **A translation fails closed.** Everything that the design uses is either translated or rejected
  with its source location ([`diagnostics`](api/diagnostics.md)): nothing is skipped, and there
  are no warnings that drop meaning.
