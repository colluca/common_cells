# Formal Verification Properties
These formal properties (`*_properties.sv`) and scripts (`*.sby`) are used for
formal verification of `common_cells` IPs and are meant to be used with
`SymbiYosys`.

## Note on Tools
Point the `YOSYS` and `SBY` variables to your `Yosys` and `SymbiYosys`
installations.

The `fifo`, `counter` and `fall_through_register` proofs read their sources with
`read -formal` and need the commercial `Yosys` (tested with the Symbiotic EDA
Edition [20190105A]). All other proofs use the open-source
[yosys-slang](https://github.com/povik/yosys-slang) frontend.

## Usage
Call `make all` to run all tests.

### ECC
The `ecc` target proves the four cases documented in the header of
`cc_ecc_decode.sv` for the `cc_ecc_encode`/`cc_ecc_decode` pair, over a set of
`DataWidth` values chosen to bracket every parity-width transition that proves
quickly. `make all` runs its `cover` task as well as the proof: the properties
constrain where the injected bit errors may land, and the cover task is what
shows those positions are reachable, so a proof resting on an unsatisfiable
assumption cannot pass unnoticed.

To repeat the proof over every parity-width transition up to the module default
of `DataWidth` 64, which took around 45 minutes in one local run and is not
part of `make all`:

    sby -f ecc.sby sweep

### Spec-based verification with pulp-formal
Some combinational IPs are checked against a single canonical specification by
[pulp-formal](pulp-formal/README.md). They are listed in `SPEC_IPS` in the `Makefile`: `cc_lzc`,
`cc_heaviside`, `cc_boxcar`, `cc_onehot`, `cc_popcount`, `cc_binary_to_gray`
and `cc_gray_to_binary`. Each `cc_<ip>` has a directory with two files:

| File | Role |
|---|---|
| `cc_<ip>/cc_<ip>_spec.sv` | Canonical executable spec: a simple model with the same ports as `cc_<ip>` |
| `cc_<ip>/scope.yaml` | What is checked: the parameter values to prove |

`make cc_<ip>.check` (e.g. `make cc_lzc.check`) runs pulp-formal on `cc_<ip>`
and writes `build/cc_<ip>/report.json`, and `make spec_checks` runs them all. Each
fails unless every obligation is proven. The spec and scope define what
"correct" means, so changes to them need the same care in review as RTL
changes, especially when both change together.

To add an IP, write its spec and scope, list the spec in the `formal` target of
`Bender.yml`, and add the IP to `SPEC_IPS` in the `Makefile`. The checks always
run, as their dependencies are not tracked.
