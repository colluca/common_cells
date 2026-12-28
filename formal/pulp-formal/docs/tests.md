# Tests

```sh
(cd formal/pulp-formal && pytest [--backend jasper|sv2lean])
make -C formal pulp_formal_test [BACKEND=jasper|sv2lean]   # or, with the tools of the Makefile
```

Tests of one backend are marked `yosys_only`, `jasper_only` or `sv2lean_only`, and are skipped with the others.
The fixture IPs have no Lean proofs, so with `--backend sv2lean` the tests on them are skipped, and the Lean tests run on `cc_binary_to_gray` and its checked-in proofs; they need sv2lean on the path, Lake and sv2lean's built Lean package (`make -C formal pulp_formal_test BACKEND=sv2lean` provides all three).

The tests use their own fixture IPs, in [`tests/fixtures/`](../tests/fixtures).
They check that the runner proves correct designs, and rejects:

- faulty designs;
- faulty or incomplete specs;
- predicate specs that allow several outputs or none for some input in their domain;
- undefined or empty domains, and domains on outputs;
- unsupported properties;
- undeclared outputs, and malformed care masks;
- faults in unmasked bits, and masks that hide outputs or are not determined;
- state in a combinational IP;
- for sequential IPs, faults that need the reset rule or unbounded proofs to be caught.
