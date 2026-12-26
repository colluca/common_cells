# Obligations and report

As introduced in the [Specifications](specs.md) page, pulp-formal does more than verify an RTL implementation against its spec; it also performs several checks on the spec itself.

This page lists all **proof obligations**, or **obligations** for short: statements about the DUT, its spec, or both, enforced by pulp-formal.

## Obligations

<div class="nowrap-2" markdown>

| Obligation | Spec forms | Meaning |
|---|---|---|
| `interface` | `executable`, `predicate` | The port lists of the DUT and the spec must match. For an executable spec, all ports must have the same names, directions and widths. For a predicate spec, the names and widths are the same, but the outputs of the DUT are inputs of the spec. Any spec may also have [care masks](specs.md#completeness-and-care-masks): an extra output `<out>_care` for an output `<out>` of the DUT, of the same width. No other ports are allowed. |
| `fragment` | all | The DUT and the spec meet the rules of the `fragment` set in the [scope](scopes.md). Combinational: neither DUT nor spec have state, and their properties are immediate or in `initial` blocks, never clocked. Sequential: the clock and reset of the scope are 1-bit inputs of the DUT. Both: their only formal statements are assertions and assumptions. |
| [`spec.domain_determinism`](#specdomain_determinism) | all | The domain is well defined: it does not depend on undefined or undriven bits, nor on the initial state of a sequential spec. |
| [`spec.determinism`](#specdeterminism) | all | The spec is well defined on its domain: for every input in the domain, its outputs and properties do not depend on undefined or undriven bits, nor on the initial state of a sequential spec. Output bits that a care mask leaves free are exempt. |
| [`spec.domain`](#specdomain) | all | The domain is not empty (for a sequential spec: some input is legal in cycle 0, with reset asserted). For a predicate, which reads the outputs of the DUT, the assumptions must not depend on them. |
| [`spec.uniqueness`](#specuniqueness) | `predicate` | At most one output satisfies the spec for each input in the domain. The backend proves that any two outputs that both satisfy its assertions, for the same input, are the same  in their care masks and unmasked bits. |
| [`spec.totality`](#spectotality) | `predicate` | At least one output satisfies the spec for each input in the domain. |
| [`conformance`](#conformance) | `executable`, `predicate` | The DUT conforms to its spec: it is equivalent to its executable spec, or satisfies its predicate spec. |
| [`composition`](#composition) | all | The backend proves, for every input in the domain, every assertion inside the DUT, in its RTL and in the specs [bound to its submodules](composition.md), and, unless the DUT is its own spec, every assumption there, as an assertion. It is proven at once if there is none. |

</div>

## Harnesses

`interface` and `fragment` are **structural checks**: they statically inspect the ports, the state and the properties of the DUT and the spec, so there is nothing to prove.
All other obligations are statements about the behaviour of the DUT and the spec, for every input, and must be proven by a [backend](backends.md).
`spec.totality` follows from another obligation; each of the others is proven on a **harness** of its own.

A harness turns an obligation into a design that a formal tool can work on.
pulp-formal generates the same harness for every backend, consisting of two parts:

- A **top module**, which instantiates the DUT, the spec, or both, with the parameter values of the configuration, and leaves their inputs free, so that a proof covers every input.
  It may also state an assertion of its own, e.g. that two outputs are equal, which must be proven too, or a cover.
- A **role table**, which says what happens to the assertions and assumptions written inside each instance.
  By default, assertions are proven and assumptions are assumed.
  A role can turn one into the other, or drop it.

Two rules apply to every harness:

- **Undefined values:** every `x` and undriven bit is a free value, chosen independently in each instance.
- **Reset sequence:** every register starts with an arbitrary value, reset is asserted in cycle 0 and free afterwards, and assertions must hold in every cycle, from cycle 0.

The following sections describe the harness of each obligation, and the statement that it proves.
They use the notation of the [Specifications](specs.md) page: $x$ is an input, $y$ an output, $D$ the input domain, $f$ an executable model, $P$ a predicate and $M$ a care mask.
For a sequential IP, $x$ and $y$ are arbitrary-length input and output sequences.

### `spec.domain_determinism`

**Top module:**

![Two copies of the specification, a and b, read the same free input x. The top module checks nothing itself.](assets/harness-domain-determinism.svg)

**Role table:**

| Instance | Assumptions | Assertions |
|---|---|---|
| Spec, copy $a$ | assumed | dropped |
| Spec, copy $b$ | proven | dropped |

**Statement:**

The statement is made by the existing assumptions of copy $b$, which the role table turns into assertions:

$$
\forall x:\quad x \in D_a \implies x \in D_b
$$

The copies differ only in their free values: undefined bits and, for a sequential spec, the initial state.
If these affected the domain, some input would be in the domain of one copy but not of the other.
One direction is enough, as the two copies are interchangeable.

### `spec.determinism`

#### Executable model

**Top module:**

![Two copies of the executable model, a and b, read the same free input x. The top module asserts that their outputs are equal, on the unmasked bits, and so are their care masks.](assets/harness-determinism.svg)

**Role table:**

| Instance | Assumptions | Assertions |
|---|---|---|
| Spec, copy $a$ | assumed | – |
| Spec, copy $b$ | assumed | – |

**Statement:**

The statement is made by an assertion added to the top module.
Both copies must give the same care masks, and the same outputs, with the bits that the care masks leave free set to 0.
For the [FIFO](specs.md#completeness-of-an-executable-model), for example:

```systemverilog
always_comb pf_outputs_equal: assert (
  {(a_data_o & a_data_o_care), a_data_o_care, a_empty_o} ==
  {(b_data_o & b_data_o_care), b_data_o_care, b_empty_o}
);
```

$$
\forall x \in D:\quad M_a(x) = M_b(x) \,\land\, \left( f_a(x) = f_b(x) \,\lor\, \lnot M_a(x) \right)
$$

#### Predicate

**Top module:**

![Two copies of the predicate, a and b, read the same free input x and the same free output y of the DUT. The top module asserts that their care masks are equal.](assets/harness-determinism-predicate.svg)

**Role table:**

| Instance | Assumptions | Assertions |
|---|---|---|
| Spec, copy $a$ | assumed | assumed |
| Spec, copy $b$ | assumed | proven |

**Statement:**

The statement has two parts.
Both copies must accept the same outputs of the DUT: this is stated by the existing assertions of the spec, assumed in copy $a$ and proven in copy $b$.
Both copies must also give the same care masks, the only outputs of a predicate: if the spec has any, this is stated by an assertion added to the top module.
For the [FIFO](specs.md#completeness-of-a-predicate), for example:

```systemverilog
always_comb pf_outputs_equal: assert ({a_data_o_care} == {b_data_o_care});
```

$$
\forall x \in D,\ y:\quad P_a(x, y) \implies P_b(x, y) \,\land\, M_a(x, y) = M_b(x, y)
$$

### `spec.domain`

**Top module:**

![The specification reads a free input x and, for a predicate, a free output y of the DUT. A cover statement of the top module is always true: it is reachable if some input satisfies the assumptions of the specification.](assets/harness-domain.svg)

**Role table:**

| Instance | Assumptions | Assertions |
|---|---|---|
| Spec | assumed | dropped |

**Statement:**

The statement is made by a `cover` added to the top module, not by an assertion, as it is about some input and not every input.
The condition of the `cover` is always true, so it is reachable if and only if some input satisfies the assumptions of the spec:

```systemverilog
always_comb pf_domain_not_empty: cover (1'b1);
```

$$
\exists x:\quad x \in D
$$

With an empty domain, every other statement would hold trivially, whatever the DUT does.
For a sequential spec, the input must be legal in cycle 0, i.e. with reset asserted.

For a predicate, the same harness is also used for a structural check: no assumption may depend on an output of the DUT.

### `spec.uniqueness`

**Top module:**

![Two copies of the predicate read the same free input x, and each a free output of its own, y1 and y2. The two outputs are compared, on the unmasked bits, and so are the care masks that the copies give.](assets/harness-uniqueness.svg)

**Role table:**

| Instance | Assumptions | Assertions |
|---|---|---|
| Spec, copy 1 | assumed | assumed |
| Spec, copy 2 | assumed | assumed |

**Statement:**

The statement is made by an assertion added to the top module, `pf_unique`; the existing assertions of the spec are only assumed.
The outputs $y_1$ and $y_2$ are free, as the DUT is not part of the harness.
If both are correct for the same input, their care masks must be equal, and so must the outputs, where unmasked:

$$
\begin{aligned}
\forall x \in D,\ y_1, y_2:\quad & P(x, y_1) \land P(x, y_2) \implies\\
& M(x, y_1) = M(x, y_2) \,\land\, \left( y_1 = y_2 \,\lor\, \lnot M(x, y_1) \right)
\end{aligned}
$$

### `spec.totality`

This obligation has no harness.

**Statement:**

No assertion makes this statement, as it follows from `conformance`.
Every input in the domain must have a correct output:

$$
\forall x \in D:\quad \exists y:\ P(x, y)
$$

`conformance` already proves $P(x, \mathrm{DUT}(x))$ for every $x \in D$, so $y = \mathrm{DUT}(x)$ is such an output.

### `conformance`

#### Executable model

**Top module:**

![The same free input x goes to the specification, the golden model, and to the implementation, under verification. The top module compares the actual outputs to the expected ones, on the bits that the specification leaves unmasked.](assets/harness-conformance.svg)

**Role table:**

| Instance | Assumptions | Assertions |
|---|---|---|
| DUT | dropped | dropped |
| Spec | assumed | – |

**Statement:**

The statement is made by assertions added to the top module, one for each output of the DUT.
Each output must equal that of the spec, except for the bits that its care mask leaves free.
For the [FIFO](specs.md#completeness-of-an-executable-model), for example:

```systemverilog
always_comb pf_equal_data_o: assert (
  (dut_data_o & spec_data_o_care) == (spec_data_o & spec_data_o_care)
);
always_comb pf_equal_empty_o: assert (dut_empty_o == spec_empty_o);
```

$$
\forall x \in D:\quad \mathrm{DUT}(x) = f(x) \,\lor\, \lnot M(x)
$$

#### Predicate

**Top module:**

![The free input x goes to the implementation, under verification, which gives the actual output y. The specification, the predicate P, reads both x and y. The top module checks nothing itself.](assets/harness-conformance-predicate.svg)

**Role table:**

| Instance | Assumptions | Assertions |
|---|---|---|
| DUT | dropped | dropped |
| Spec | assumed | proven |

**Statement:**

The statement is made by the existing assertions of the spec, which read the outputs of the DUT:

$$
\forall x \in D:\quad P(x, \mathrm{DUT}(x))
$$

### `composition`

**Top module:**

![The implementation reads a free input x. It contains submodules, to which their own specifications are bound. The specification of the implementation reads the same input x and, if it is a predicate, the actual output y. The top module checks nothing itself.](assets/harness-composition.svg)

**Role table:**

| Instance | Assumptions | Assertions |
|---|---|---|
| DUT | proven | proven |
| Spec | assumed | dropped |

**Statement:**

The statement is made by the existing properties inside the DUT: those in its RTL, in its submodules, and in the specs [bound to them](composition.md).
The role table turns the assumptions among them into assertions.
With $Q$ the set of these properties:

$$
\forall x \in D,\ q \in Q:\quad q(x)
$$

If the DUT is its own spec, the top module contains the DUT alone.
Its assumptions define the domain, so they are assumed, and only its assertions are proven.

## Report

`prove` writes `<builddir>/<ip>/report.json`.
It holds the **status** of every obligation and the overall **claim** that follows from them, along with the tool versions, the parameter values, the configurations proven, and the wall-clock time of the run.

Each obligation has one of these statuses:

| Status | Meaning |
|---|---|
| `PROVEN` | Established by the method above |
| `FAILED` | Counterexample found (its trace is the evidence) |
| `TIMEOUT`, `UNKNOWN` | The tool did not decide, e.g. it only proved a bounded number of cycles |
| `UNSUPPORTED` | Unsupported fragment |
| `ERROR` | Invalid run or tool failure |
| `MISSING` | Expected but not run |

The claim is the overall verdict on the IP: a single value, the `claim` field of the report, which sums up the statuses of all obligations.
It is one of:

| Claim | When |
|---|---|
| `VERIFIED` | Every obligation is proven, for every legal value of the parameters (`sv2lean` only, see [Lean proofs](lean.md)) |
| `VERIFIED_FOR_DECLARED_CONFIGURATIONS` | Every obligation is proven, but only for the configurations that the scope declares |
| `RTL_AS_SPEC`, `RTL_AS_SPEC_FOR_DECLARED_CONFIGURATIONS` | The same two claims for an RTL-as-spec IP: its RTL is a valid spec. Nothing was proven against it, so it is not verified |
| `PARTIALLY_VERIFIED` | Only some configurations are fully proven |
| `UNVERIFIED` | Otherwise |
