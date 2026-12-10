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
Some combinational IPs have a single canonical specification, and are checked by
[pulp-formal](pulp-formal/README.md). They are listed in `SPEC_IPS` in the `Makefile`: `cc_lzc`,
`cc_heaviside`, `cc_boxcar`, `cc_onehot`, `cc_popcount`, `cc_binary_to_gray`,
`cc_gray_to_binary`, `cc_ecc_encode`, `cc_stream_join`, `cc_stream_join_dynamic` and
`cc_stream_filter`. Each `cc_<ip>` has a directory with these files:

| File | Role |
|---|---|
| `cc_<ip>/cc_<ip>_spec.sv` | Canonical spec: a simple model with the same ports as `cc_<ip>`, or assertions on its inputs and outputs (`cc_gray_to_binary`). Its assumptions, if any, restrict the inputs it is specified for; see the [pulp-formal README](pulp-formal/README.md). Absent if the RTL is its own spec |
| `cc_<ip>/scope.yaml` | What is checked: the kind of spec and the parameter values to prove |

The RTL of `cc_stream_join` and of `cc_stream_filter` is its own spec (`spec_kind: rtl` in
their scopes), as a separate spec would only restate it. pulp-formal only checks that the
RTL is a valid spec, and never reports it as verified.

`make cc_<ip>.check` (e.g. `make cc_lzc.check`) runs pulp-formal on `cc_<ip>`
and writes `build/cc_<ip>/report.json`, and `make spec_checks` runs them all. Each
fails unless every obligation is proven. The checks always run, as their
dependencies are not tracked; CI reruns all of them on every change.

`make spec_manifest` writes `build/spec_manifest.yaml`, which lists the DUT and the
absolute path of the scope file of each IP in `SPEC_IPS`. Pass it to `pulp-formal prove` or
`pulp-formal review` with `--manifest` to run on all of these IPs in one call.

`make spec_status` shows the verification status of every IP of the package, from the
reports of the last `make spec_checks`: which IPs have no spec yet and, for the others, the
claim and the status of each obligation over their configurations. It proves nothing itself.

To add an IP, write its spec and scope, list the spec in the `formal` target of
`Bender.yml`, and add the IP to `SPEC_IPS` in the `Makefile`. Write a separate spec only
where it is a useful abstraction of the RTL, or where the RTL should be free to change
while its behaviour does not; otherwise make the RTL its own spec. A separate spec may
instantiate other separate specs, never RTL. The [pulp-formal README](pulp-formal/README.md)
gives these rules in full; reviewers enforce them.

#### Reviewing changes to specs
A proof shows that the RTL meets its spec, never that the spec is right. So the specs define what "correct" means, and a change to them
needs a functional review. On every pull request, the `Spec Review` CI job warns about such
changes, annotating changed spec files.

To review the changes from `origin/master` to the working tree (including
staged, unstaged and untracked changes) for all IPs in `SPEC_IPS`, or for a single one, run:

    make spec_review [REVIEW_BASE=<revision>] [REVIEW_HEAD=<revision>]
    make cc_<ip>.review [REVIEW_BASE=<revision>] [REVIEW_HEAD=<revision>]

With `REVIEW_HEAD`, the changes up to that revision are reviewed instead, as in CI.
