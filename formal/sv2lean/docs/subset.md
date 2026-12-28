# Supported SystemVerilog subset

The node types of the AST in [`parametric_ir.py`](api/parametric_ir.md) define the
constructs that can be read: [`slang_source.py`](api/slang_source.md) refuses any syntax
it cannot turn into one of them, and any operator outside their lists. In a package, it marks
such an item as unsupported instead, and fails only if the item is used by a module.
[`lower.py`](api/lower.md) narrows them to the subset below, refusing what it cannot
translate (types, selects, drivers, properties).

| Construct | Translated as |
|---|---|
| `#!sv parameter` of type `#!sv int`, `#!sv int unsigned`, `#!sv integer`, `#!sv byte`, `#!sv shortint`, `#!sv longint`, `#!sv bit`, `#!sv logic` (one bit), or an enumeration declared in a package | A field of `Params`, a `BitVec` of the type's width |
| `#!sv localparam` (header, body or generate block), typed or not | A definition over the parameters |
| Enumerations declared in a package | A constant for each member that the modules use, see [Packages](translation.md#packages) |
| Functions declared in a package, with input arguments, literal widths, and a body of only `#!sv if` and `#!sv return` in which every path returns; they may call each other, but not recursively | A Lean function, if the modules use it |
| ANSI ports and variables `#!sv logic`/`#!sv bit`/`#!sv wire` with one packed range | Inputs, outputs and signals of `Op.rangeWidth msb lsb` bits |
| Variables and ports with two packed ranges, `#!sv logic [N-1:0][W-1:0] x`, read and written whole or by element `#!sv x[i]` | A vector of `N * W` bits, `elemRead` and `elemWrite` |
| `#!sv assign`, `#!sv always_comb`, instances with named parameters and connections | Drivers, ordered by the signals they read and write |
| Blocking assignment, `#!sv x[i] = e`, `#!sv if`/`#!sv else`, block-local variables | SSA `let`s, `bitWrite`, a `mux` per assigned variable |
| `#!sv for (int k = start; k >= 0; k--)` with a static `start` | `forDown`, with its count a static expression of the parameters |
| `#!sv for (int k = 0; k < stop; k++)`, also with an `#!sv int unsigned` variable, with a static `stop` | `forUp`, with its count a static expression of the parameters |
| `#!sv if`/`#!sv else` generate blocks on the parameters, and generate loops `#!sv for (genvar k = 0; k < stop; k++)` that assign bits or elements of signals declared outside the loop | A `mux` on a definition over the parameters, `forUp`, and `settle` for drivers that read each other, see [Generate blocks](translation.md#generate-blocks) |
| Operators `#!sv ~ ! - + * & | ^ == != < <= > >= && || ?:`, powers of two `#!sv 2 ** e`, `#!sv $clog2()`, reductions `#!sv |` and `#!sv &`, `#!sv {}`, `#!sv {n{}}`, selects `#!sv [i]` and `#!sv [m:l]`, casts to a type `#!sv int'()`, `#!sv T'()`, to a static size `#!sv W'()`, `#!sv signed'()`, `#!sv unsigned'()`, literals (sized, unsized, `#!sv '0`, `#!sv '1`) | SVCore operations, with SV sizing |
| Immediate `#!sv assert`, `#!sv assume`, `#!sv cover` at the top of `#!sv always_comb`, or on parameters only in `#!sv initial` | Properties, evaluated in a step or on the parameters alone |
| One `#!sv always_ff @(posedge clk [or negedge/posedge rst])`, nonblocking assignments, asynchronous reset first, next state reading registers and inputs only | `next` and `output` programs, standalone only: they have no trace semantics or propositions yet, so pulp-formal's `lean` backend is combinational |

The constructs below are unsupported, and raise an error:

| Category | Unsupported |
|---|---|
| Parameters and ports | Type parameters, non-ANSI ports |
| Types | `#!sv typedef`s and enumerations declared outside a package, unpacked dimensions, more than two packed dimensions |
| Functions and packages | Functions declared in a module, other package items that the design uses |
| Expressions | Division and shifts, X/Z literals, dynamic reads whose index depends on runtime signals |
| Procedural code | `#!sv case`, other loops, `#!sv always @`, part-select writes |
| Generate constructs | `#!sv case` generate constructs; declarations, `#!sv initial` and `#!sv always_comb` blocks in a generate loop; instances in any generate block |
| Drivers | Multiple drivers of a signal, undriven signals, combinational loops |
| Properties | Properties inside an `#!sv if` or a loop, concurrent properties inside a procedure |

