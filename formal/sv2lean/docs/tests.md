# Tests

```sh
(cd formal/sv2lean && pytest)
```

- [`tests/test_translate.py`](../tests/test_translate.py): unit tests of sizing, obligations, choices, instances,
  objectives, reproducibility, the command line, and refused constructs with their locations.
- [`tests/test_regen_hand.py`](../tests/test_regen_hand.py): the translator's programs for `cc_binary_to_gray`, its spec and
  a counter fixture are proven equal, by `rfl`, to the hand translations in [`SVCoreTests`](../lean/SVCoreTests)
  ([`tests/lean/RegenHand.lean`](../tests/lean/RegenHand.lean)).
- [`tests/test_validation.py`](../tests/test_validation.py): independently of the proofs, on `cc_binary_to_gray`:
  - the generated widths equal slang's elaborated widths, inside and outside the legal domain;
  - the generated programs, evaluated in Lean, compute the reflected Gray code on every input
    at small widths and on random inputs at width 64 ([`tests/lean/EvalGray.lean`](../tests/lean/EvalGray.lean));
  - they agree with a Verilator simulation of the RTL and spec on the same inputs, and a
    mutated RTL is caught.

  On `cc_lzc`, the generated programs agree with a Verilator simulation at several widths, in
  both modes and for two values of the [choices](translation.md#procedural-code-and-choices), and
  a past bug of the RTL shows in its translation. On the modules of
  [`tests/sv/generate.sv`](../tests/sv/generate.sv), the obligations of
  [generated logic](translation.md#generate-blocks) are proven where they hold, and refuted for a
  signal with two drivers, a combinational loop and a driver out of range
  ([`tests/lean/Generate.lean`](../tests/lean/Generate.lean)).

  The tests that simulate are skipped when Verilator 5 is not installed.

CI runs the tests and the Lean build in [`.github/workflows/formal-lean.yml`](../../../.github/workflows/formal-lean.yml).
