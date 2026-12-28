# Supported SystemVerilog subset

The node types of the AST in [`parametric_ir.py`](api/parametric_ir.md) define the
constructs that can be read: [`slang_source.py`](api/slang_source.md) refuses any syntax
it cannot turn into one of them, and any operator outside their lists.
[`lower.py`](api/lower.md) narrows them to the subset below, refusing what it cannot
translate (types, selects, drivers, properties).

| Construct | Translated as |
|---|---|
| `#!sv parameter` of type `#!sv int`, `#!sv int unsigned`, `#!sv integer`, `#!sv byte`, `#!sv shortint`, `#!sv longint`, `#!sv bit`, `#!sv logic` (one bit) | A field of `Params`, a `BitVec` of the type's width |
| `#!sv localparam` (header or body), typed or not | A definition over the parameters |
| ANSI ports and variables `#!sv logic`/`#!sv bit`/`#!sv wire` with one packed range | Inputs, outputs and signals of `Op.rangeWidth msb lsb` bits |
| `#!sv assign`, `#!sv always_comb`, instances with named parameters and connections | Drivers, ordered by the signals they read and write |
| Blocking assignment, `#!sv x[i] = e`, `#!sv if`/`#!sv else`, block-local variables | SSA `let`s, `bitWrite`, a `mux` per assigned variable |
| `#!sv for (int k = start; k >= 0; k--)` with a static `start` | `forDown`, with its count a static expression of the parameters |
| Operators `#!sv ~ ! - + & | ^ == != < <= > >= && || ?:`, reductions `#!sv |` and `#!sv &`, `#!sv {}`, `#!sv {n{}}`, selects `#!sv [i]` and `#!sv [m:l]`, casts `#!sv int'()`, `#!sv T'()`, `#!sv signed'()`, `#!sv unsigned'()`, literals (sized, unsized, `#!sv '0`, `#!sv '1`) | SVCore operations, with SV sizing |
| Immediate `#!sv assert`, `#!sv assume`, `#!sv cover` at the top of `#!sv always_comb`, or on parameters only in `#!sv initial` | Properties, evaluated in a step or on the parameters alone |
| One `#!sv always_ff @(posedge clk [or negedge/posedge rst])`, nonblocking assignments, asynchronous reset first, next state reading registers and inputs only | `next` and `output` programs, standalone only: they have no trace semantics or propositions yet, so pulp-formal's `lean` backend is combinational |

Refused, with a location: type parameters, `#!sv case`, other loops, `#!sv always @`, generate
constructs, functions, multiplication and shifts, X/Z literals, part-select writes, dynamic
reads whose index depends on runtime signals, properties inside an `if` or a loop, concurrent
properties inside a procedure, unpacked dimensions, non-ANSI ports, multiple drivers of a
signal, combinational loops and undriven signals.

A concurrent property of a module is listed in the manifest (`untranslated_properties`) but not
translated. An objective whose harness holds one, in its top or in any instance, is refused.
