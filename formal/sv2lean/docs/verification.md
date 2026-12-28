# Verification

[Translation](translation.md) turns SV modules into Lean programs. This page is about using
them to verify a design: what you write, what sv2lean states from it, and what is left to prove.

sv2lean states what to prove, but it does not prove anything, and a translation is not a
verification result. You write three things:

1. A *harness*: a top module, in SV, that instantiates the design (and its spec, if any) and
   states the properties to check as SV assertions, assumptions and covers.
2. An *objective* for the harness, in a JSON file: which module is the top, its kind (prove,
   cover or witness), and how to treat the properties inside its instances.
3. A Lean proof of the proposition that sv2lean emits for the objective.

[pulp-formal](../../pulp-formal/README.md)
generates the harnesses and objectives of its obligations and admits the proofs. This page
describes the generic mechanism underneath, which knows nothing about specific obligations.

## Harnesses

A harness is ordinary SV, read with the other sources (`--file` or the command file). Its
properties are of three kinds:

- `assume`: a hypothesis. An assumption that reads only parameters (in an `initial` block)
  restricts the legal parameters; any other restricts the inputs.
- `assert`: what must hold under the assumptions.
- `cover`: something that must be reachable, in a cover or witness objective.

The properties of every module it instantiates count too, with their instance path: the
assumption `legal_width` of the instance `i_spec` is `i_spec.legal_width`. This is what makes
the design and its spec usable unchanged inside a harness, and what [roles](#roles) adjust.

## The objectives file

`--objectives` takes a JSON file that holds a list of objectives, at most one of each kind per
harness. Its structure is given by the JSON schema
[`objectives.schema.json`](../src/sv2lean/objectives.schema.json), which sv2lean checks the file
against before translating anything:

```json
[
  {"top": "equiv", "kind": "prove", "roles": [
    {"action": "remove", "flavor": "assert", "instance": "i_dut"},
    {"action": "remove", "flavor": "assume", "instance": "i_dut"}]},
  {"top": "domain", "kind": "cover", "roles": [
    {"action": "remove", "flavor": "assert", "instance": ""}]}
]
```

| Key     | Required | Value                                                                           |
|---------|----------|---------------------------------------------------------------------------------|
| `top`   | yes      | The name of the harness's top module. It is translated: `--objectives` takes the place of `--top`, which cannot be given with it. |
| `kind`  | yes      | `prove`, `cover` or `witness`.                                                  |
| `roles` | no       | A list of [roles](#roles), applied in order. Default: none.                     |

A file that does not match the schema (an unknown key, a missing or unknown `kind`, a
malformed role, ...) is an input error, and so are two objectives of the same kind on the same
top, which the schema cannot express. Two more rules depend on the kind:

- a `prove` objective must have no `cover` in its harness;
- a `cover` or `witness` objective needs at least one `cover` in the top module itself (not in
  an instance), evaluated in a step (not in an `initial` block).

The command is that of [Usage](usage.md):

```sh
sv2lean translate --flist sources.f --file equiv.sv --file domain.sv \
    --objectives objectives.json --out out/
```

## What an objective states

For each objective, sv2lean adds the proposition to prove to the namespace of its top,
`#!lean Gen.<top>` in `Gen/<top>.lean`, as a definition named after its kind:
`prove_objective`, `cover_objective` or `witness_objective`.

First the roles change the kind of properties, then the remaining assumptions and assertions
are sorted as in [Properties and objectives](translation.md#properties-and-objectives): those
that read only parameters (`SA`, `SG`) and the others (`DA`, `DG`). For every value of the
parameters `p`, of their declared SV types:

- prove: `#!lean ∀ p, SA p → (wf p ∧ SG p ∧ (∀ i c, DA p i c → DG p i c))`;
- cover: `#!lean ∀ p, SA p → (wf p ∧ SG p ∧ (∃ i c, DA p i c ∧ C p i c))`, with `C` the covers of the
  top;
- witness: `#!lean ∃ p, SA p ∧ wf p ∧ SG p ∧ (∃ i c, DA p i c ∧ C p i c)`.

`i` are the inputs of the top and `c` its [choices](translation.md#procedural-code-and-choices), so
a property must hold whatever value an undefined signal takes. `wf` is the
[well-formedness](translation.md#well-formedness) of the harness and of every instance in it: every
objective proves that the translation is faithful for the legal parameters. Since it proves `wf`
under `SA` only, an out-of-range read in the condition of an assumption in `SA` would make the
parameter values it reaches excluded rather than flagged. None can occur in the
[supported subset](subset.md): these conditions read only parameters, which have no packed range,
so they contain no select. A cover objective quantifies the parameters
universally too: some input must reach the cover for *every* legal parameter value, not for one.
A witness quantifies them existentially: *some* legal parameter value, and some input for it,
reach the cover. Prove and cover objectives hold trivially if no parameter value meets `SA`;
a witness does not.

The docstring of an objective lists the roles and every property in each group, with its SV
location and text, so the proposition can be read against the sources. `manifest.json` holds
the same lists, under `objectives`, with the kind and the Lean name of each objective.

## Roles

A property inside an instance does not always keep its meaning in the objective. Suppose a
harness `equiv` instantiates a design `i_dut` next to its spec `i_spec`, and asserts that their outputs
are equal. The spec's assumptions say which inputs matter, so they stay hypotheses. But to
check only the equivalence, the design's own properties should be left out. Proving instead
that the design is used correctly (e.g., by its parent in a hierarchical design) would turn its assumptions into assertions.

An objective's *roles* change the kind of properties before they are sorted. A role has three
fields. `instance` is an instance path from the top (`a.b`, or `''` for the whole top), and the
role applies to the properties stated in that instance and those of the instances below it. `flavor`
(`assume` or `assert`) restricts it to properties of that kind. `action` says what they become:
`to_assume`, `to_assert`, or `remove` to drop them. Without roles, every property keeps its
kind. Covers are not affected by roles.

Roles apply in order, and each matches properties by the kind earlier roles left them, so two
roles cannot swap the assertions and assumptions of an instance `x`. After `to_assume` on the
assertions of `x`, all its properties are assumptions, and a `to_assert` on the assumptions of
`x` turns them all into assertions.

## Examples

The first three examples check `cc_binary_to_gray` against its spec, `cc_binary_to_gray_spec`,
which has one property, an assumption on its parameter:

```sv
initial begin
  legal_width: assume (Width > 0 && Width <= 32'h7FFF_FFFF);
end
```

### Equivalence with a spec

The harness `equiv` feeds the same input to the design and the spec, and asserts that their
outputs are equal:

```sv
module equiv #(
  parameter int unsigned Width = 1
) (
  input logic [Width-1:0] in_a_i
);
  logic [Width-1:0] dut_z_o;
  logic [Width-1:0] spec_z_o;
  cc_binary_to_gray      #(.Width(Width)) i_dut  (.a_i(in_a_i), .z_o(dut_z_o));
  cc_binary_to_gray_spec #(.Width(Width)) i_spec (.a_i(in_a_i), .z_o(spec_z_o));
  always_comb equal_z_o: assert (dut_z_o == spec_z_o);
endmodule
```

The objective removes the design's own properties, so that only the equivalence is checked,
under the spec's assumptions:

```json
{"top": "equiv", "kind": "prove", "roles": [
  {"action": "remove", "flavor": "assert", "instance": "i_dut"},
  {"action": "remove", "flavor": "assume", "instance": "i_dut"}]}
```

sv2lean emits, in `Gen/equiv.lean`:

```lean
/-- The prove objective of the harness `equiv`, from its roles:
- remove assert in `i_dut`
- remove assume in `i_dut`

Parameter-only assumptions:
- `i_spec.legal_width` (cc_binary_to_gray_spec.sv:29:5): `(Width > 0) && (Width <= 32'h7FFF_FFFF)`
Parameter-only assertions: none.
Assumptions: none.
Assertions:
- `equal_z_o` (equiv.sv:10:15): `dut_z_o == spec_z_o` -/
def prove_objective : Prop :=
  ∀ p : Params,
    prop.i_spec.legal_width p = 1#1 →
    wf p ∧
    ∀ (i : Inputs p) (c : Choices p),
      prop.equal_z_o p i c = 1#1
```

The spec's parameter assumption has become the premise on `p`, and the equivalence the
conclusion for every input.

### Some input is legal

An equivalence holds trivially if no input meets the assumptions. A cover objective rules this
out. The harness `domain` instantiates the spec alone and covers `1'b1`, which holds as soon as
the assumptions do:

```sv
module domain #(
  parameter int unsigned Width = 1
) (
  input logic [Width-1:0] in_a_i
);
  logic [Width-1:0] spec_z_o;
  cc_binary_to_gray_spec #(.Width(Width)) i_spec (.a_i(in_a_i), .z_o(spec_z_o));
  always_comb not_empty: cover (1'b1);
endmodule
```

```json
{"top": "domain", "kind": "cover", "roles": [
  {"action": "remove", "flavor": "assert", "instance": ""}]}
```

The role drops every assertion, so that only the assumptions constrain the input:

```lean
def cover_objective : Prop :=
  ∀ p : Params,
    prop.i_spec.legal_width p = 1#1 →
    wf p ∧
    ∃ (i : Inputs p) (c : Choices p),
      prop.not_empty p i c = 1#1
```

### Some parameter value is legal

Both objectives above hold trivially if no value of `Width` meets `legal_width`. A witness
objective on the same harness rules this out:

```json
{"top": "domain", "kind": "witness", "roles": [
  {"action": "remove", "flavor": "assert", "instance": ""}]}
```

```lean
def witness_objective : Prop :=
  ∃ p : Params,
    prop.i_spec.legal_width p = 1#1 ∧
    wf p ∧
    ∃ (i : Inputs p) (c : Choices p),
      prop.not_empty p i c = 1#1
```

It follows from the cover objective and a single legal value of `Width`.

### Using a module correctly

The assumptions of a module are requirements on whoever instantiates it. In a hierarchical
design, a parent uses its submodules correctly if its own assumptions imply theirs. Here
`double` doubles its input and assumes that this does not overflow; `quad` doubles twice, and
assumes that its input leaves room for both:

```sv
module double #(
  parameter int unsigned W = 8
) (
  input  logic [W-1:0] a_i,
  output logic [W-1:0] z_o
);
  initial legal_w: assume (W >= 1);
  always_comb no_overflow: assume (a_i[W-1] == 1'b0);
  assign z_o = a_i + a_i;
  always_comb doubled: assert (z_o[0] == 1'b0);
endmodule

module quad #(
  parameter int unsigned W = 8
) (
  input  logic [W-1:0] a_i,
  output logic [W-1:0] z_o
);
  logic [W-1:0] mid;
  initial legal_w: assume (W >= 2);
  always_comb no_overflow: assume (a_i[W-1:W-2] == 2'b00);
  double #(.W(W)) i_lo (.a_i(a_i), .z_o(mid));
  double #(.W(W)) i_hi (.a_i(mid), .z_o(z_o));
endmodule
```

Here `quad` is itself the harness. The objective turns the assumptions of both instances into
assertions, and keeps those of `quad`, the parent, as hypotheses. A single role on `''` would
not do, since it would turn the parent's assumptions into assertions too:

```json
{"top": "quad", "kind": "prove", "roles": [
  {"action": "to_assert", "flavor": "assume", "instance": "i_lo"},
  {"action": "to_assert", "flavor": "assume", "instance": "i_hi"}]}
```

```lean
def prove_objective : Prop :=
  ∀ p : Params,
    prop.legal_w p = 1#1 →
    wf p ∧
    prop.i_lo.legal_w p = 1#1 ∧
    prop.i_hi.legal_w p = 1#1 ∧
    ∀ (i : Inputs p) (c : Choices p),
      prop.no_overflow p i c = 1#1 →
      (prop.i_lo.no_overflow p i c = 1#1) ∧
      (prop.i_lo.doubled p i c = 1#1) ∧
      (prop.i_hi.no_overflow p i c = 1#1) ∧
      (prop.i_hi.doubled p i c = 1#1)
```

The parameter assumptions of the instances have become assertions on the parameters (`SG`):
`W >= 2` must imply `W >= 1`. The assertions of the instances are still there, so the objective
also proves `doubled` in both. If they are proven on `double` on its own, two more roles,
`remove` of `assert` in `i_lo` and in `i_hi`, leave only the requirements.

### Two copies of a spec

A harness may instantiate the same module twice. To check that a spec's outputs do not depend on
its undefined bits, a harness can instantiate two copies, `i_a` and `i_b`, on the same inputs,
and assert that their outputs are equal. The assertions of a copy are not to be proven here,
but they restrict its outputs, so they become assumptions:

```json
{"top": "determinism", "kind": "prove", "roles": [
  {"action": "to_assume", "flavor": "assert", "instance": "i_a"}]}
```

The two copies read the same undefined bits only if they are given the same choices. They are
not: each instance has its own choices in `c`, so the objective requires the outputs to agree
whatever value each copy's undefined bits take.

## Proving an objective

A proof is a Lean module that imports the generated ones and proves their objectives:

```lean
theorem equiv_holds : Gen.equiv.prove_objective := ...
theorem domain_reachable : Gen.domain.cover_objective := ...
theorem domain_witness : Gen.domain.witness_objective := ...
```

Which objectives a verification needs is up to whoever writes them, not sv2lean.
pulp-formal, for instance, asks for a witness only on the domain of the spec.

`sv2lean lean-path` gives the Lean library that the generated modules need (SVCore, with its
lemmas in `#!lean SVCore.Lemmas`). A proof usually starts from the parameter assumptions, derives
the widths of the signals from them, proves `wf`, and then reasons about `run` bit by bit. The
proofs of `cc_binary_to_gray`,
[`Proofs.lean`](../../specs/cc_binary_to_gray/lean_proofs/Proofs.lean),
follow this pattern; pulp-formal builds the generated modules in a workspace and checks that
such a module proves exactly the propositions it expects.

## Limits

- A harness must be combinational: sv2lean refuses an objective whose top is sequential.
- A requirement that an instance's assumptions read no signal of the top (`independent`) is
  refused.
- Concurrent properties are not translated: sv2lean refuses an objective whose harness holds one.
