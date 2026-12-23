# Tests

```sh
(cd formal/sv2lean && pytest)
```

- [`tests/test_translate.py`](../tests/test_translate.py): unit tests of sizing, obligations, choices, instances,
  objectives, reproducibility, the command line, and refused constructs with their locations.
- [`tests/test_regen_hand.py`](../tests/test_regen_hand.py): the translator's programs for `cc_binary_to_gray`, its spec and
  a counter fixture are proven equal, by `rfl`, to the hand translations in [`SVCoreTests`](../lean/SVCoreTests)
  ([`tests/lean/RegenHand.lean`](../tests/lean/RegenHand.lean)).
- [`tests/test_validation.py`](../tests/test_validation.py): on `cc_binary_to_gray`, independently of the proofs:
  - the generated widths equal slang's elaborated widths, inside and outside the legal domain;
  - the generated programs, evaluated in Lean, compute the reflected Gray code on every input
    at small widths and on random inputs at width 64 ([`tests/lean/EvalGray.lean`](../tests/lean/EvalGray.lean));
  - they agree with a Verilator simulation of the RTL and spec on the same inputs, and a
    mutated RTL is caught. These tests are skipped when Verilator 5 is not installed.

CI runs the tests and the Lean build in [`.github/workflows/formal-lean.yml`](../../../.github/workflows/formal-lean.yml).
