# Specifications

## Implementation vs. specification

The **implementation** of an IP says **how** the IP computes its outputs.
It is often optimized to meet the area, timing and power targets of the hardware, and not for describing the functionality of the IP.
The **specification** of an IP says **what** the IP does, and doesn't necessarily say anything about how it does it.
It is written to be read and reviewed by a person, so it is optimized for clarity.

![The specification describes what the IP does, and is optimized for clarity, for human review. The implementation describes how the IP computes its outputs, and is optimized for the area, timing and power of the hardware.](assets/impl-vs-spec.svg)

Formal verification proves that the implementation _conforms_ to the specification: **for every input** that the IP may receive, its outputs are those that the specification requires.

![Conformance: the same input x goes to the specification, the golden model, and to the implementation, under verification. Their outputs, expected and actual, are compared, for every input x that the IP may receive.](assets/conformance.svg)

The proof does not make the IP correct by itself.
It moves the question of correctness from the RTL implementation to the spec: an IP is only as correct as the spec it is verified against.
Whether the spec describes the intended behaviour cannot be proven, only reviewed by a person.
So a spec is useful only when it makes an IP easier to review: the aim is to reduce human effort and cognitive complexity and make what a person must review as small and simple as possible.

A spec that is no simpler than the implementation only restates it, and the proof that the two agree shows little.
For many simple IPs, the RTL is already the simplest description of their behaviour.
The implementation of such an IP can be seen as its own spec.

## Two forms of specifications

A specification can take one of two forms: an [executable model](#executable-model) or a [predicate](#predicate).

### Executable model

An executable model computes, for each input, the output that the DUT must give.
For example, the functionality of a population counter can be simply specified as:

```systemverilog
assign popcount_o = PopcountWidth'($countones(data_i));
```

independent of how the implementation actually counts the bits, e.g., with a chain or with a tree of adders.

Mathematically, a spec in this form is a function $f$ from an input $x$ to the output $y=f(x)$ that the DUT must give:

$$
f : X \to Y
$$

The DUT conforms to it if it computes the same function, i.e. if its outputs $\mathrm{DUT}(x)$ equal $f(x)$ for every input, as illustrated above:

$$
\forall x:\quad \mathrm{DUT}(x) = f(x)
$$

This form suits IPs for which checking the outputs is most easily done by computing them.

### Predicate

Another way to represent a spec is as a predicate $P$: a function from an input-output pair $(x, y)$ to a boolean, which says whether $y$ is a correct output for $x$:

$$
P : X \times Y \to \lbrace \mathrm{true}, \mathrm{false} \rbrace
$$

The DUT conforms to it if the predicate determines that each of its outputs is a correct one:

$$
\forall x:\quad P(x, \mathrm{DUT}(x))
$$

and this check is performed through the following harness:

![Conformance to a predicate: the input x goes to the implementation, under verification, which gives the actual output y. The specification, the predicate P, reads both x and y, and checks whether y is correct for x, for every input x that the IP may receive.](assets/conformance-predicate.svg)

Mathematically, any executable model can be expressed as a predicate $P(x, y) := (y = f(x))$, so a predicate can state anything that an executable model can, though they may state it differently.

As an example, consider an integer divider.
Checking if the result of the division is correct is simpler than computing it.
In fact, it is sufficient to test that the quotient and the remainder produced by the DUT give back the dividend, with a remainder smaller than the divisor:

```systemverilog
always_comb begin
  assert (quotient_o * divisor_i + remainder_o == dividend_i && remainder_o < divisor_i);
end
```

This form therefore suits IPs whose outputs are easier to check than to compute.

## Input domain

A spec need not define the behaviour of the DUT for every input.
The quotient of a division by zero, for example, is undefined, and no output satisfies the spec above.

The spec can therefore define an input domain $D \subseteq X$, by excluding all inputs $x \notin D$:

```systemverilog
always_comb begin
  nonzero_divisor: assume (divisor_i != '0);
  divides:         assert (quotient_o * divisor_i + remainder_o == dividend_i && remainder_o < divisor_i);
end
```

Every proof covers the inputs in the domain only: the quantifiers $\forall x$ in the formulas above range over $x \in D$.

The domain is part of the spec, and is reviewed as such.
The DUT is not allowed to narrow the domain: pulp-formal ignores its assumptions, so the DUT must conform to its spec on the whole domain.

By definition, input domain assumptions may read the inputs of the DUT only, never its outputs.

## Completeness and care masks

According to the definitions in [Two forms of specifications](#two-forms-of-specifications), a spec defines a single output for every input in its domain.
Sometimes, though, the value of an output does not matter.

Consider the output of an empty FIFO, for example: as there is no data to read, its value is unimportant.
Leaving it **free** allows multiple implementations, which can be explored based on their power, performance and area (PPA) characteristics: the output could show whatever word the memory holds at the read pointer, which needs no extra logic, or it could keep its previous value, which avoids switching activity downstream.

This could be achieved in several ways.
For example, an executable model could leave a signal undriven or drive it with an `x`, and a predicate could simply accept several outputs for the same input.
These cases are hard to distinguish from an **incomplete** spec, i.e., one that does not define a unique output value for every input in its domain by mistake.
For example, if the predicate of the divider [above](#predicate) omitted `remainder_o < divisor_i`, it would accept several results for 7 / 2: not only a quotient of 3 with remainder 1, but also 2 with remainder 3, 1 with remainder 5, and 0 with remainder 7.

Instead, pulp-formal requires that every spec be **complete**, and that outputs are explicitly ignored using **don't cares** or **care masks**.

### Completeness of an executable model

A function gives exactly one output for each input, so an executable model would be complete by construction.
A SystemVerilog module however is not always a function: an `x` or an undriven signal can represent free values.
pulp-formal checks, with the [`spec.determinism`](obligations.md#obligations) obligation, that free values never affect a specification's output.

To leave bits of an output `<out>` free, the spec must explicitly drive a **care mask**: an additional output `<out>_care`, as wide as `<out>`.
Each bit of the mask says whether the corresponding bit of `<out>` is masked (0), i.e. free, or unmasked (1).
In the case of the FIFO:

```systemverilog
module fifo_spec (
  // ...
  output logic                 empty_o,
  output logic [DataWidth-1:0] data_o,
  output logic [DataWidth-1:0] data_o_care
);
  // ...
  assign data_o_care = {DataWidth{!empty_o}};
endmodule
```

Mathematically, the mask is a second function $M$ of the input, and the conformance check becomes:

$$
\forall x \in D:\quad \mathrm{DUT}(x) = f(x) \,\lor\, \lnot M(x)
$$

### Completeness of a predicate

A binary predicate may accept no output for some input, $\exists x \in D: \forall y: \lnot P(x, y)$, if its assertions contradict each other, or several outputs, $\exists x \in D,\ y_1 \neq y_2: P(x, y_1) \land P(x, y_2)$, if they say too little.

A predicate which satisfies the opposite conditions is said to be, respectively, **left-total** and **right-unique**:

$$
\begin{aligned}
\text{left-total:}&\quad \forall x \in D:\quad \exists y:\ P(x, y)\\
\text{right-unique:}&\quad \forall x \in D,\ y_1, y_2:\quad P(x, y_1) \land P(x, y_2) \implies y_1 = y_2
\end{aligned}
$$

With both, $P$ accepts exactly one output for each input. pulp-formal checks these respectively through the [`spec.totality`](obligations.md#obligations) and [`spec.uniqueness`](obligations.md#obligations) obligations.

A predicate must declare free outputs with a care mask too:

```systemverilog
module fifo_spec (
  // ...
  input  logic                 empty_o,
  input  logic [DataWidth-1:0] data_o,
  output logic [DataWidth-1:0] data_o_care
);
  // ... computes expected_empty and expected_data
  always_comb begin
    assert (empty_o == expected_empty);
    assert (empty_o || data_o == expected_data);
  end
  assign data_o_care = {DataWidth{!expected_empty}};
endmodule
```

The conformance check does not depend on the mask, as the mask does not itself relax the assertions: the assertions themselves must leave `data_o` free when the FIFO is empty, here with `empty_o ||`.

The mask only declares that this freedom is intended, so that uniqueness of masked outputs is not required, and the uniqueness check becomes:

$$
\forall x \in D,\ y_1, y_2:\quad P(x, y_1) \land P(x, y_2) \implies y_1 = y_2 \,\lor\, \lnot M(x)
$$

Finally, as for executable models, the [`spec.determinism`](obligations.md#obligations) obligation checks that no unknown (`x`) or undriven signals enter the predicate, i.e., that the predicate itself is a function: $P(x, y)$ is either true or false for every input $x \in D$ and output $y$.

## Composition

A spec may be **composite**: it may instantiate other IPs, which have specs of their own.
A composite spec **inherits** the [input domains](#input-domain) of its submodules, and does not need to state them again: pulp-formal excludes every input for which a submodule would be driven outside of its domain.

Let $E$ be the inputs that satisfy the assumptions stated in the composite spec itself, $S$ the set of its submodules, $D_s$ the input domain of a submodule $s$, and $x_s(x)$ the inputs that $s$ receives when those of the composite spec are $x$.
The input domain of the composite spec is:

$$
D = \lbrace x \in E \mid \forall s \in S:\ x_s(x) \in D_s \rbrace
$$

The inherited domain must be reviewed as part of the spec: using a submodule outside of its domain by mistake is not reported as a failure, but silently narrows the domain.
