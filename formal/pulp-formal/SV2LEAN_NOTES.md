# sv2lean in pulp-formal: implementation notes

Working notes for adding the `sv2lean` backend to pulp-formal, following the implementation
plan (`SV2LEAN_IMPLEMENTATION_PLAN.md`, revision 3), on pulp-formal's side: its baseline, the
parts of the runner a symbolic backend touches, the legality the canonical specs must state,
and, from M1, the shared parameterized harnesses, the `sv2lean` backend and its proof admission. The translator, sv2lean, lives in `formal/sv2lean/` and is documented in
`formal/sv2lean/docs/`. Nothing here is a verification claim
about an IP.

Baseline: `adb8def` on branch `sv2lean`, unchanged at the start of M0.

## M1 status (2026-12-21)

M1 is **done on this machine**: `cc_binary_to_gray` is accepted, `VERIFIED`,
for every value of `Width` of its declared type (`int unsigned`) that satisfies `legal_width`
(§M1.5), also with the formal file list that bender generates (§M1.8). Two items remain:
the legacy fixture suite with Yosys and Jasper (the harness tops changed, §M1.1), which needs a
machine with the tools, and a first run of the CI job. The Verilator differential tests run
and pass (sv2lean §D).

| M1 item (plan §13) | Status |
|---|---|
| Step 2: one parameterized top per harness, concrete = same text with defaults set | Done (§M1.1); parity tests; slang elaborates all 567 concrete harnesses of the 46 IPs (130 configurations) as before. Legacy suite with Yosys/Jasper: **pending** |
| Step 3: `--backend sv2lean`, free binding, one job, `prepare` and `prove` | Done (§M1.2, §M1.3) |
| Step 3: propositions for `∃ p, P p`, interface, fragment, determinism, domain, conformance | Done (§M1.3) |
| Step 3: admission by audit, hash checks and a fresh build | Done (§M1.4), with the limits there |
| Step 4: `cc_binary_to_gray` proven for all legal `Width`; concrete backends rerun | Proven (§M1.5); concrete rerun **pending** (no Yosys/Jasper) |
| Step 5: wrong RTL bit rejected, spec unchanged | Done (§M1.6) |
| Step 6: CI job, Make targets | Written (§M1.6); not run here |

## M0 status (2026-12-20)

M0 is **done**, with one caveat: the legacy backend tests could not run here (no Yosys or
Jasper, §1). The legality the Lean examples assume was approved and added to
`cc_binary_to_gray_spec` on 2026-12-21 (§3.2).

| M0 item | Status |
|---|---|
| Baseline: existing tests, versions, results | Done (§1); the backend fixture tests need Yosys, which is absent |
| Inspect `Backend`, `Job`, gate, roles, scope, report, binds, file list, reset sampling | Done (§2) |
| Smallest common `Harness` change for symbolic ports and parameter forwarding | Proposed (§2.6) |
| Inventory parameter checks, propose migration to canonical assumptions | Done (§3); `cc_binary_to_gray` applied, the others for review |
| slang spike, dependencies, Lake project, dialect, Lean examples, audit, decision record | Done, in sv2lean (its M0 status) |

## 1. Baseline

Environment: macOS 27.0 (arm64), Python 3.12.16 in a scratch virtual environment made by
`uv`. Neither Yosys, the yosys-slang plugin, SymbiYosys, Jasper, Verilator nor bender is
installed (bender 0.32.1 and Verilator 5.054 were installed with Homebrew for M1, §M1.8). elan 4.5.0 was installed for the Lean part (sv2lean §3).

```sh
uv venv --python 3.12 venv
uv pip install --python venv/bin/python -e 'formal/pulp-formal[test]'
cd formal/pulp-formal && ../../venv/bin/pytest -q -p no:cacheprovider
```

Result: **100 passed, 63 failed, 25 skipped**, in 4.7 s.

- The 63 failures all raise `FileNotFoundError: [Errno 2] No such file or directory:
  'yosys'`: they are the end-to-end fixture tests (`test_care`, `test_composition`,
  `test_domains`, `test_gate`, `test_manifest`, `test_predicate`, `test_rtl_as_spec`), which
  run the slang frontend in Yosys. They say nothing about pulp-formal's behaviour.
- The 25 skipped tests are marked `jasper_only`.
- The 100 that pass need no tool: `test_review` 27, `test_scope` 20, `test_manifest` 15,
  `test_status` 13, `test_report` 11, `test_bind` 6, `test_sequential` 3 (Jasper result
  parsing), `test_cli` 2, `test_predicate` 2, `test_rtl_as_spec` 1.

The legacy backend results therefore still need a machine with Yosys and yosys-slang (and
Jasper for the sequential tests). They must be rerun there before any change to
`harnesses.py`, `gate.py` or the backends is merged.

## 2. The existing implementation, as it bears on a symbolic backend

### 2.1 Where the concrete configuration is fixed

A configuration becomes concrete before any harness exists:

1. `gate.run_obligations` expands `scope.configurations(scope)` and builds one `Job` per
   configuration (`gate.py:133-149`).
2. `gate.run_job` calls `frontend.submodules(job)`, which elaborates the spec with slang in
   Yosys at `job.cfg` (`read_slang -G Name=value`) to find its submodules, then
   `bind.bindings` and `frontend.elaborate`, which elaborate the DUT and the spec again,
   with the binds, into an AST and two netlists (`gate.py:57-99`, `frontend.py:62-127`).
3. `frontend.Design` holds `Side.ports` as `{name: (direction, width)}` with an integer
   width read from the netlist, the state cells, and the properties as
   `Property(flavor, concurrent, procedure)` (`frontend.py:31-59`).
4. `harnesses._Builder` declares the ports of every top as `input logic [w-1:0] name`
   (`harnesses._module`) and instantiates the DUT and the spec with the configuration's values,
   `#(.Width(3))` (`harnesses._params`).

So a harness is not parameterized today: its top module holds the integer widths and
parameter values of one configuration. `interface` compares integer widths, and `fragment`
reads state cells from the concrete netlist.

### 2.2 Harnesses and roles

`Harness(name, top, roles, targets, proven, failed, cover, strip, independent)`. A role
(`Role(action, flavor, instance)`) turns the assertions or assumptions inside an instance
into the other kind or removes them, in order; `_targets` computes which properties remain
assertions. A harness proves that the remaining assumptions imply the remaining assertions,
or, with `cover`, that the remaining assumptions are satisfiable. `independent` asks the
backend to show that the assumptions of an instance read no signal with a prefix (a
predicate spec's domain must not read DUT outputs). The obligation-to-harness map is
`harnesses.OBLIGATIONS`; `gate.OBLIGATIONS` gives the obligations of each spec kind and
`gate.totality` derives `spec.totality` from `conformance`.

The builder has no backend-specific branch. A free-parameter harness can therefore keep
every formula and role table, if the top module can be written once with its parameters
left open (§2.6).

### 2.3 Backend contract

`Backend.prove(job, design, checks, proofs) -> {harness name: result}`, with `versions(tools)`
and `fragments`. A result is `{status, detail, evidence}`. The proofs count only if every
check is proven; Yosys stops after a failed check, Jasper runs all harnesses in one session.
`cli.prove_one` skips an IP whose fragment the backend does not support, writing no report.

### 2.4 Reset and sampling (the compatibility contract)

From `jasper_backend.PROCS` and `tests/test_sequential.py`:

- One clock and one reset per sequential scope (defaults `clk_i`, active-low `rst_ni`);
  `fragment` checks that both are 1-bit DUT inputs.
- `reset -init_state <empty file>`: no reset analysis, every register starts with an
  arbitrary value, and declared initial values are ignored
  (`test_design_that_relies_on_an_initial_value_fails`).
- `assume -bound 1 "rst == asserted"`: reset is asserted in cycle 0 only, and free from
  cycle 1 (`test_reset_after_cycle_0_is_explored`).
- Every assertion is checked in every cycle from cycle 0. A bounded result is `UNKNOWN`.
- `spec.domain` is a cover in cycle 0 with reset asserted.

Not yet established from the code: exactly when Jasper evaluates an immediate assertion in
`always_comb` relative to an asynchronous reset in the same cycle, and how concurrent
properties with `disable iff` are sampled in cycle 0. The Lean trace semantics (M2) must
match Jasper on these, so they need a directed Jasper test on a machine that has it. The
two-cycle-reset and initial-value tests above are good starting points.

### 2.5 Binds and file lists

`bind.bindings` finds `X_spec.sv` in the file list for every submodule `X` of the spec,
reads the spec's ports and parameters from slang's AST (with no overrides), and writes
`bind X X_spec #(.P(P), .T(type(port))) i_pf_spec (...)`. A predicate spec connects to every
port, an executable spec to its inputs only. `slang.flist_entries` parses a slang command
file: `+incdir+`, `+define+`, nested `-F`, files; any other option is an error. Both
backends also define `SYNTHESIS`; the `formal/Makefile` file list adds
`ASSERTS_OVERRIDE_ON`, which re-enables the assertion macros under `SYNTHESIS` (§3.1).

### 2.6 Proposed smallest common change: one parameterized top per harness

*Implemented in M1 (§M1.1), with one difference: every top declares the DUT's parameter port
list, also the harnesses of the spec alone, as a spec's header may read what a top cannot.*

Write each harness's top module once, with the DUT's own parameter declarations, and bind
the parameters either way:

```systemverilog
// Generated by pulp-formal. The DUT and its spec.
module pf_conformance #(
  parameter int unsigned Width = 1      // the DUT's declaration (type and default)
) (
  input logic [Width-1:0] in_a_i        // the DUT's declared port type
);
  logic [Width-1:0] dut_z_o, spec_z_o;
  cc_binary_to_gray      #(.Width(Width)) i_dut  (.a_i(in_a_i), .z_o(dut_z_o));
  cc_binary_to_gray_spec #(.Width(Width)) i_spec (.a_i(in_a_i), .z_o(spec_z_o));
  always_comb pf_equal_z_o: assert (dut_z_o == spec_z_o);
endmodule
```

- **Concrete binding** (Yosys, Jasper): the same text with each parameter's default set to
  the configuration's value. This deterministic specialization of the shared harness needs
  no backend change (no `-G` on the top, no Jasper `-parameter`), and elaborates to the
  same widths as today's `logic [w-1:0]` declarations.
- **Free binding** (Lean): sv2lean ignores the defaults and quantifies over every public
  value parameter of its declared type.

The changes:

- The frontend gives each side's public parameters as declared, `(name, kind, type text,
  default text)` with localparams included, and each port's declared type text, from
  slang's source-level syntax (sv2lean §1). Concrete integer widths are still read for the
  concrete `interface` check.
- `harnesses._module` declares the parameter list and uses declared port types; `_params(cfg)`
  becomes forwarding by name, `.P(P)` (type parameters too: slang forwards those by name in
  an ordinary instantiation, unlike in a `bind`). Wires (`dut_`, `spec_`, `a_`, `b_`) take
  the declared type of their port. Care masks take the spec's declared mask type.
- `Job` gets a binding, concrete or free; `run_obligations` builds one free job instead of
  expanding the grid when the backend asks for it (`lean`).

Formulas, role tables and targets stay in `_Builder` and are shared by construction. A
parity test can assert that the concrete and free tops differ only in parameter defaults.
Risks to check with real tools: a localparam in a port type (`cc_fifo`'s `UsageWidth`)
must be redeclared in the top; and a DUT whose parameter type depends on another parameter
(`cc_delta_counter`'s `parameter logic [Width-1:0] RstVal`) must keep its declaration order.

## 3. Parameter checks and proposed canonical legality (for review)

Only §3.2 has been applied, after review (2026-12-21). Each other item is a proposed change to a canonical
spec, to be reviewed as such.

### 3.1 How SV tools treat parameter values at the edges of their types

In the free binding every value of a parameter's declared type is included, so degenerate
values matter. slang's concrete elaboration (pyslang 12.2.0, `formal/sv2lean/spikes/m0/slang_cst_spike.py`)
shows that range bounds are interpreted as signed 32-bit integers:

| Configuration | slang's result |
|---|---|
| `cc_binary_to_gray`, `Width=0` | Ports `logic[-1:0]`, 2 bits; warnings `RangeOOB`, `WidthTruncate`; no error |
| `cc_binary_to_gray_spec`, `Width=0` | Ports `logic[-1:0]`; the loop from `int'(Width) - 1 = -1` never runs, so `z_o` is never assigned |
| `cc_binary_to_gray`, `Width=32'hFFFFFFFF` | Ports `logic[-2:0]`, 3 bits; no error |
| `cc_binary_to_gray`, `Width=2**24-1` | `PackedTypeTooLarge`: `a_ext` has `2**24` bits, over slang's limit of `2**24-1` (the spec elaborates) |
| `cc_binary_to_gray` and its spec, `Width` = `2**24`, `2**31`, `2**31+1` | `PackedTypeTooLarge` |
| `cc_fifo_spec`, `Depth=0` | `UsageWidth=1`; `data_t [Depth-1:0]` holds 2 entries |
| `cc_fifo_spec`, `Depth=32'hFFFFFFFF` | `UsageWidth=1`: `cnt_width` computes `Depth + 1` in `int unsigned`, which wraps to 0 |
| `cc_fifo_spec`, `DataWidth=0` | `data_t` is `logic[-1:0]`, 2 bits |

The bound `Width-1` is read as a signed 32-bit value (`0` gives `[-1:0]`, `32'hFFFFFFFF`
gives `[-2:0]`), so `logic [Width-1:0]` denotes `Width` bits only for `1 <= Width <= 2**31`,
and slang elaborates at most `2**24-1` bits. Outside that range the meaning is a tool
artefact (negative indices, wrapped bounds); other tools may differ. The translator must either model it exactly or reject it; the legal domain of
the spec, not the translator, should say whether those values are intended. The slang size
limit is a practical limit only and is not proposed as legality.

### 3.2 `cc_binary_to_gray` (M1)

- RTL checks: none. The scope grid, `Width` in [1, 64], is the only thing that excludes
  `Width=0` today, and the free binding ignores the grid.
- The RTL uses `logic [Width:0] a_ext` and `a_ext[Width:1]`: its bounds hold `Width`
  itself, so in slang they are meaningful for `Width <= 2**31 - 1` only.
- The spec loops from `int k = int'(Width) - 1`. For `Width > 2**31` the start is negative
  and `z_o` is never assigned (for `Width = 2**31` it is right only by signed wraparound).

Proposal: add to `cc_binary_to_gray_spec`

```systemverilog
// Legal configurations: at least one bit, and every bound fits a positive `int`.
initial begin
  legal_width: assume (Width > 0 && Width <= 32'h7FFF_FFFF);
end
```

The lower bound is a genuine restriction (an empty converter has no meaning, and slang
gives it 2-bit ports). The upper bound follows from SV's signed range bounds and the spec's
own `int` loop, not from a tool limit. Alternatives for review:

1. `Width > 0` only, and fix the spec loop to count with an unsigned index. Conformance
   would then still fail for `Width >= 2**31` on the RTL's `[Width:0]` bounds, so a full
   claim over `Width > 0` would need an RTL change too.
2. The proposal above, which keeps RTL and spec as they are and states the intended domain.

Recommendation: 2. It keeps every configuration of the current grid, and the restriction
only excludes values that no SV tool elaborates as `Width` bits.

**Applied** (approved 2026-12-21): `legal_width` in an `initial` block of
`formal/specs/cc_binary_to_gray/cc_binary_to_gray_spec.sv`, after its ports, and in its header.
The spec's SHA-256 after the change was
`e901410c195fa046548d2b7b352ca00aca9c39f8363dd0818639bf7242d3fa17`; after a later edit that
removed the header comment line about the legal configurations (2026-12-21, the assumption
unchanged) it is `6d7d3df9a6c1cb5087a894f49553f32e3f2c39dc49ee2cd297b82a6a39d7d3c5`. There was no RTL
check to migrate, so the RTL is unchanged. `pulp-formal review --base HEAD` flags the
change as a change of the canonical spec, as it should. For the concrete backends the
assumption holds for every value of the scope grid (`Width` 1 to 64), so their results
should not change: the Yosys backend lowers it as a constant assumption, and Jasper ignores
`initial` blocks. Neither was rerun here (no tools, §1). slang reads it as an immediate
assumption in an `initial` block and elaborates the spec without diagnostics at widths 1, 3
and 64.

### 3.3 `cc_fifo` (M3)

- RTL check: `ASSERT_INIT(depth_0, Depth > 0, ...)` (`src/cc_fifo.sv:129`), active in the
  formal flow through `ASSERTS_OVERRIDE_ON`. No obligation proves it: conformance drops the
  properties of the DUT.
- Contradiction: the RTL comments that "depth can be arbitrary from 0 to 2**32" and has a
  `Depth == 0` pass-through branch (`gen_pass_through`), yet asserts `Depth > 0`. The spec
  does not model a pass-through (at `Depth=0` its `full_o` is set on an empty queue).
- `cnt_width(Depth)` wraps at `Depth = 2**32 - 1` (§3.1), so `usage_o` is 1 bit there.
- `data_t` is a type parameter; per the plan, its free semantics or a reported
  default-derived specialization needs review before M3.

Proposal (to settle by M3, not needed for M1): `legal_depth: assume (Depth > 0)` in an
`initial` block of `cc_fifo_spec`, matching the RTL assertion and the reviewed grid, plus a
reviewed decision on the upper end (a bound such as `Depth < 32'hFFFF_FFFF`, or fixing
`cnt_width`) and on whether `DataWidth=0` is intended. The pass-through comment should be
corrected or the spec extended; that is a design question for the owners.

### 3.4 Other RTL static checks among the IPs pulp-formal checks

Each is a candidate canonical assumption when its IP is migrated, after the same review:

| IP | Check |
|---|---|
| `cc_lzc` | `ASSERT_INIT(width_0, Width > 0)` |
| `cc_popcount` | `$error` in a generate branch: `InputWidth >= 1` (an elaboration error, not an assertion) |
| `cc_stream_join_dynamic`, `cc_stream_mux` | `NumInp >= 1` |
| `cc_stream_fork`, `cc_stream_fork_dynamic` | `NumOup >= 1` |
| `cc_serial_deglitch` | `Threshold >= 1` |
| `cc_majority_vote_filter` | `WindowLen >= 2`, `Threshold >= 1`, `Threshold <= WindowLen` |
| `cc_stream_downsizer`, `cc_stream_upsizer` | `WideWidth % NarrowWidth == 0` |
| `cc_lfsr` | `OutWidth <= LfsrWidth`, `RstVal > 0`, `LfsrWidth` within the mask table, mask bit set, cipher layers only at 64 bits |
| `cc_lfsr_8bit`, `cc_lfsr_16bit` | `Width <= 8`, `Width <= 16` |
| `cc_plru_tree` | `Entries == 2**LogEntries`, `Entries >= 2` |
| `cc_exp_backoff` | `MaxExp > 0`, `MaxExp <= 16`, `Seed > 0` |
| `cc_rr_arb_tree` | `NumIn` nonzero, `!(LockIn && ExtPrio)` |
| `cc_stream_arbiter` | `$fatal` on an invalid `ArbMode` |

Without `ASSERTS_OVERRIDE_ON` (only `SYNTHESIS`), the `ASSERT_INIT` checks disappear from
the source (sv2lean §1). A migrated assumption in the canonical spec is visible to every backend
whatever the defines.

Other parameter-typing features the free binding must handle, found on the way:
`cc_delta_counter` has `parameter logic [Width-1:0] RstVal` (a value parameter whose type
depends on another), `cc_lzc` an enum parameter `lzc_mode_e Mode`, and
`cc_spill_register_flushable` an independent type parameter `data_t = logic`.

## M1. Implementation

### M1.1 The shared parameterized harnesses

`source.py` reads the declarations of modules from slang's source-level syntax (pyslang
12.2.0, now a dependency of pulp-formal): the parameter port list as written (each item's
kind, type, name and default), the ANSI ports with their declared types, the modules
instantiated, and the property statements. `frontend.elaborate` adds them to the `Design`
(`decls`). `harnesses.py` writes each top once:

```systemverilog
// Generated by pulp-formal. The DUT and its spec.
module pf_conformance #(
  parameter int unsigned Width = 1      // concrete binding: the configuration's value
) (
  input logic [Width-1:0] in_a_i
);
  logic [Width-1:0] dut_z_o;
  logic [Width-1:0] spec_z_o;
  cc_binary_to_gray #(.Width(Width)) i_dut (.a_i(in_a_i), .z_o(dut_z_o));
  cc_binary_to_gray_spec #(.Width(Width)) i_spec (.a_i(in_a_i), .z_o(spec_z_o));
  always_comb pf_equal_z_o: assert (dut_z_o == spec_z_o);
endmodule
```

- Every top declares the DUT's parameter port list (public parameters, localparams and
  localparam types, which port types may read) and forwards the DUT's public parameters by
  name to the DUT and those the spec declares to the spec. A concrete binding sets the
  defaults of the public parameters in the scope's configuration, and changes nothing else.
- Ports and wires take the types the DUT declares; a spec's port takes the DUT's type of the
  port of the same name, and a care mask that of the output it masks. The spec's own header
  cannot always be repeated: `cc_ecc_encode_spec`'s localparam calls `parity_width`, a
  function of the spec's body.
- Formulas, roles and targets are untouched: the free and concrete harnesses come from the same
  `_Builder` methods.

Changes of behavior of the legacy flow, all on cases no current IP has:

1. A parameter the scope sets but the DUT does not declare is a `HarnessError` when the harness
   is built (it was a slang error at elaboration).
2. A spec parameter not set by the scope now takes the DUT's default, as the top forwards it,
   instead of the spec's own. No IP's DUT and spec defaults differ (checked).
3. A spec port that the DUT does not have, or whose elaborated width differs from the DUT
   port's, gives no harness (`HarnessError`); `interface` fails on it, and the spec checks are
   then not run, like the proofs. The spec checks used to run on the spec's own ports, even
   when `interface` failed.
4. The declared ports of the DUT and the spec must be those elaborated (names and
   directions), or the harnesses are refused.

Validation without Yosys or Jasper:

- `tests/test_harnesses_free.py`: for the fixtures `lzc`, `counter`, `fifo` and
  `cc_binary_to_gray`, at the first and last configuration, the concrete and free tops differ
  only in the defaults of the public parameters, with the same roles and targets; the
  concrete tops of `cc_binary_to_gray` elaborate with slang at widths 1, 7 and 64 with the
  configuration's values in the instances and the port widths of the DUT.
- An elaboration check outside the test suite (the old `harnesses.py` from `HEAD` beside the
  new one; slang on the formal file list): for each of the 46 IPs and up to three
  configurations of its scope (130), every harness (567) elaborates to the same top ports and
  widths, the same parameter values in every instance (type parameters compared as canonical
  types), the same instance port widths and no slang error, with the same roles, targets and
  cover/strip/independent settings. The first run found the `cc_ecc_*` problem above.

What this does not show is how Yosys names the modules of a parameterized top
(`<module>$pf_<harness>.<path>`, which the Yosys backend selects on), or how Jasper's `elaborate
-top` treats its defaults: hence the legacy suite before merging.

### M1.2 The free binding in the gate

A backend states its binding (`Backend.binding`). For `lean` (`free`), `run_obligations`
builds one job, `free`, before any grid expansion, and `run_job` takes the design from the
declarations (`frontend.declare`), with no elaboration: a port's "width" is its declared type
with the localparams it reads expanded, and the properties are every property statement in the
syntax of the DUT and of the modules it instantiates, in every generate branch. Then the gate
as before: the obligations of the spec kind, blocking and derived totality. Specific to the free
path:

- `interface` (`frontend.free_interface`): same public parameters (names, kinds, types) in DUT
  and spec, and the ports the spec kind requires, of the same declared types once expanded.
  Types equal as text are equal for every value of the parameters; types that differ as text
  are UNSUPPORTED, not FAILED (their equality under the legality is not checked yet); a missing
  port or a different direction is FAILED.
- `fragment`: decided by the backend (`Backend.fragment`): sv2lean translates the DUT and the
  spec within its subset, without state for a combinational scope.
- The specs of submodules of the spec cannot be bound yet: UNSUPPORTED.
- The report goes to `<builddir>/<ip>/report.json`, as for every backend (the last run
  wins); it has `schema_version: 2`, `coverage` (the free parameters and their SV types, the legality
  with its source, the sources and their hashes, the semantics' hash and toolchain, and the
  hashes of the admitted proof module and propositions), and the claim
  `VERIFIED` (or `RTL_AS_SPEC`),
  earned only with every obligation proven; anything else is `UNVERIFIED`, never partial.
  `domain.scope_grid_unused` records the grid it ignored.

### M1.3 The `sv2lean` backend

`lean_backend.py`, combinational scopes only. `prepare` and `prove` both:

1. write each harness's top, with its roles as an objective (`prove`, or `cover` for `domain`,
   which also has a `witness` objective);
   a harness that requires an independence check (a predicate spec's domain) is UNSUPPORTED;
2. run sv2lean on the file list, the binds and the tops (`-D SYNTHESIS`, as the backends);
3. write a fresh Lake workspace (`<builddir>/<ip>/free/lean`): the generated modules, the
   toolchain of sv2lean's Lean package, which it requires by path with ASIClib (no network),
   and `Propositions.lean`, which names each objective: `Propositions.<harness> :=
   Gen.pf_<harness>.<kind>_objective`, and `Propositions.legal_nonempty :=
   Gen.pf_domain.witness_objective`;
4. build the propositions (a failure is a translator error: ERROR).

`prepare` then writes `Proofs.scaffold.lean` (each theorem by `sorry`) and reports every
harness MISSING; `pulp-formal prepare` says whether the propositions were built and writes its
report to `<builddir>/<ip>/prepare_report.json`, next to the `report.json` of `prove`. `prove` admits `<scope dir>/lean_proofs/Proofs.lean` (or `--lean-proofs DIR`): the
obligation of a harness is PROVEN when all of its theorems are (`spec.domain` needs `domain` and
`legal_nonempty`).

For `cc_binary_to_gray` the propositions are, with `S p` the spec's `legal_width` on the harness's
parameters:

| Obligation | Proposition |
|---|---|
| `spec.domain_determinism` | `∀ p, S_a p → wf p ∧ S_b p` (copy b's assumption is asserted) |
| `spec.determinism` | `∀ p, S_a p ∧ S_b p → wf p ∧ ∀ i c, a_z_o = b_z_o` (choices `i_a__z_o`, `i_b__z_o` independent) |
| `spec.domain` | `∀ p, S p → wf p ∧ ∃ i c, cover`, and `legal_nonempty`: `∃ p, S p ∧ wf p ∧ ∃ i c, cover` |
| `conformance` | `∀ p, S p → wf p ∧ ∀ i c, dut_z_o = spec_z_o` |

### M1.4 Admission

`proof_admission.py` (sound against a careless proof author, not an adversarial one):

1. Static checks of the proof module before anything runs it: imports of `Propositions`, `Gen.*`,
   `SVCore*`, `ASIClib.*`, `Std*` only, and none of `#eval`, `#exit`, `run_cmd`/`run_elab`/
   `run_meta`/`run_tac`, `implemented_by`, `extern`, `unsafe`, `initialize`, `axiom`,
   `native_decide`, `@[init]`, `set_option debug.*`/`trust`.
2. `lake build Proofs` in the fresh workspace (kernel checks, no options from the proof).
3. A generated module `Audit.lean` imports `Proofs` and `Propositions` and runs ASIClib's
   `#asiclib_audit_pure Proofs.<t> : Propositions.<t>` per theorem; each verdict is read from
   Lean's JSON messages by line: OK with the approved axioms only (`propext`, `Quot.sound`,
   `Classical.choice`) and no compiled evaluation is PROVEN; a missing theorem, a `sorry`, a
   type mismatch (an extra hypothesis, another statement) is MISSING; a module that does not
   compile is ERROR for every theorem.
4. SHA-256 of the trusted files, before the proof module is built and after the audit: the
   generated modules and `Propositions.lean` and their `.olean`s, SVCore's sources and `.olean`s,
   and ASIClib's `Audit` source and `.olean`. A change rejects everything.

Not done (plan §10.3): OS isolation of the proof module's elaboration (it runs with the user's
rights; the static checks are defence in depth), and independent replay (SafeVerify, sv2lean
§2.3). Every `prove` regenerates the propositions from the current sources; nothing is cached.

### M1.5 `cc_binary_to_gray`, end to end

```sh
pulp-formal prepare cc_binary_to_gray --scope formal/specs/cc_binary_to_gray/scope.yaml --flist <flist>
pulp-formal prove cc_binary_to_gray --backend sv2lean --scope formal/specs/cc_binary_to_gray/scope.yaml \
    --flist <flist>            # or: make -C formal cc_binary_to_gray.lean_prove
```

Result (this machine, a file list of `src/*.sv` and the formal specs equivalent to the formal
target's, as bender is absent): **`VERIFIED`, 7 of 7 PROVEN**
(scope, interface, fragment, the three spec checks, conformance), in 2.7 s wall
clock (prepare 2.0 s). Theorem axioms: `propext`, `Quot.sound`, and `Classical.choice` for
`determinism` and `conformance`.

The proofs (`formal/specs/cc_binary_to_gray/lean_proofs/Proofs.lean`, written by Claude after
`prepare`, about 190 lines, 1 s to check) follow the M0 proof on the generated programs: under
`legal_width` every width is `Width` (`SVCore.Lemmas`), the RTL computes bit `k` as
`a[k] ^ a[k+1]`, and so does the spec's loop (an invariant by induction on the iterations),
whatever the undefined initial `z_o`; the instance parameters are `Width` itself. The legality
is used for the widths, the loop count, and the in-range reads.

### M1.6 Tests, adversarial checks, CI

pulp-formal: `pytest` gives **128 passed, 63 failed, 25 skipped** (the 63 failures are the
legacy fixture tests, all `FileNotFoundError: 'yosys'`, as at the baseline); 28 tests are new:

- `test_harnesses_free.py` (8): parity of the concrete and free tops, slang elaboration of the
  concrete tops, the free interface (proven, text mismatch UNSUPPORTED, missing port FAILED),
  bound child specs refused.
- `test_lean_admission.py` (14): a good proof accepted; `sorry`, an extra hypothesis, another
  statement, a missing theorem MISSING; `axiom`, `native_decide`, `#eval`,
  `set_option debug.*`, `@[init]`, `import Lean` refused before running; a non-compiling module ERROR; a
  trusted file changed during the build rejects everything.
- `test_lean_backend.py` (6, end to end on copies of the IP): `prepare`; the checked-in proofs
  accepted, the legacy report untouched; **a wrong RTL bit (`^` replaced by `|`) not accepted
  with the spec unchanged**; a changed legality not accepted by the old proofs; the scaffold
  and a missing proof MISSING; a sequential IP skipped.

`formal/Makefile`: `<ip>.lean_prove`, `<ip>.lean_prepare`, `lean_prove` (`LEAN_IPS :=
cc_binary_to_gray`), `sv2lean_lean`, `sv2lean_test`; opt-in, not part of `all`.
`.github/workflows/formal-lean.yml`: bender, elan, the Lean package (cached), the tests and
`lean_prove`, with each step's time in the job summary; not run yet.

### M1.7 Not done in M1

- The legacy suite with Yosys and Jasper on the new harness tops, and a rerun of
  `make cc_binary_to_gray.prove` (the spec changed in M0, the tops in M1).
- `pulp-formal status` does not read the `lean` reports yet.
- Width equality under the legality, for port types that differ as text (`interface`).
- Binding the specs of submodules in the free path; sequential scopes (M2).

### M1.8 With bender and Verilator (2026-12-21)

bender 0.32.1 and Verilator 5.054 (Homebrew). `make -C formal build/formal.flist` generates
the formal file list as the Makefile does (`bender script flist-plus -t formal -D
ASSERTS_OVERRIDE_ON`, with `common_verification` and `tech_cells_generic` checked out): 201
sources.

- `make -C formal cc_binary_to_gray.lean_prove`: **accepted**, 8 of 8 PROVEN, 12 s with
  the environment made from scratch (the run itself 4.2 s); 210 sources hashed in the report,
  locations relative to the repository.
- `make -C formal sv2lean_test`: sv2lean 36 passed (the Verilator comparison included);
  pulp-formal's Lean, admission and parity tests 28 passed.
- `make -C formal pulp_formal_test` (the legacy environment, made with the default
  `python3`, 3.9.6 here): 123 passed, 63 failed, 30 skipped; the 63 are all
  `FileNotFoundError: 'yosys'`, as at the baseline.

This found a regression, now fixed: pinning `pyslang==12.2.0` in pulp-formal (§M1.1) made the
legacy environment uninstallable with Python below 3.11, which pyslang 12 needs, while
pulp-formal declares 3.8. pulp-formal now requires `pyslang>=11,<13` (11.0 is the last for
older Pythons): on the formal file list both versions read all 268 modules and 5 packages
identically (parameters, ports and types, instances, properties), so the harness tops are
byte-identical. sv2lean keeps its pin and declares Python 3.11; the Lean targets of
`formal/Makefile` use their own environment (`build/lean-venv`, made with `LEAN_PYTHON`, the
first of python3.13, 3.12, 3.11 on the path, or python3), so the legacy one is untouched.

### M1.9 `cc_lzc` (2026-12-28)

The second IP proven for all parameters, `VERIFIED` for every legal `Width` and both values of
`Mode`; it is the example of the [tutorial](docs/tutorial.md).

- The canonical spec gained the assumption `legal_width`, that of `cc_binary_to_gray_spec`:
  a change of the spec, **to be reviewed**.
- sv2lean gained what the IP needs: enumerations and functions of packages, generate `if` and
  `for`, loops that count up, packed arrays, `*`, `2 ** e`, `$clog2` and casts to a size. The
  obligations of generated logic (each bit has one driver, no combinational loop) are described
  in its [Translation](../sv2lean/docs/translation.md#generate-blocks) page.
- With Yosys 0.72 and SymbiYosys 0.72, the harness tops of §M1.1 prove `cc_lzc` on its whole
  scope: 769 obligations, 128 of 128 configurations. The other IPs were not rerun.
- The RTL before commit `7b9eae4`, which returned a wrong count at some widths, is rejected, and
  Lean proves the negation of its `conformance` proposition.

## 4. Next: M2

1. Run the legacy suite and `make cc_binary_to_gray.prove` on a machine with Yosys,
   yosys-slang and Jasper (§M1.7); then merge the harness changes. Run the CI job.
2. Sequential scopes in the `sv2lean` backend: trace and reset semantics on ASIClib machines,
   after the reset question below (sv2lean §7).
3. Lean reports in `pulp-formal status`.

## 5. Open questions for review

1. `cc_fifo` at `Depth = 0` (§3.3): is the pass-through intended (then the spec must
   model it), or is `Depth > 0` the contract (then the comment is wrong)?
2. Asynchronous reset (sv2lean §5.3): is the projection the semantics pulp-formal wants? It
   must be checked against Jasper on the counter fixture before M2 claims parity.
3. Where should the backend fixture tests run, now that `harnesses.py` has changed (§M1.1,
   §M1.7)? They need Yosys with yosys-slang, and Jasper for the sequential ones.
4. The four changes of legacy behavior in §M1.1 (all on cases no current IP has): acceptable,
   in particular that every harness, also of the spec alone, declares the DUT's parameters and
   port types?
5. Admission (§M1.4) is not isolated from the machine and does not replay declarations
   independently: enough for trusted authors (Claude, the team), or is SafeVerify or a
   sandbox needed before the claims are relied on?
