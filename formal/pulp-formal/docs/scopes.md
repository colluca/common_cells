# Scopes

pulp-formal requires additional information to be provided in a scope file for each IP. An example is provided here, while additional details can be found in its JSON [schema](../src/pulp_formal/scope.schema.json):

```yaml
# scope.yaml
fragment: sequential
clock: clk_i
reset: {port: rst_ni, active: low}
spec_kind: predicate
parameters:
  Width: {range: [1, 64]}
  Mode: [A, B]
```

`fragment` specifies whether the IP is `combinational` (the default) or `sequential`.

`clock` and `reset` name the respective signals, required for sequential IPs, and default to the values shown here.

`spec_kind` says what form the spec of the IP is:

- `executable`: an [executable model](specs.md#executable-model) (the default)
- `predicate`: a [predicate](specs.md#predicate)
- `rtl`: there is no separate spec, treat the RTL of the DUT itself as the spec

`parameters` lists the parameter values to prove the IP for, see [Configurations](#configurations).

## Configurations

Formal tools generally work on a design with fixed parameter values, so a proof holds only for the values it was run with.
An IP is therefore proven separately for each **configuration**, i.e. each combination of parameter values.

The `parameters` entry of the scope defines a grid of configurations: all combinations of parameter values listed in the scope.
The example above has 64 values of `Width` and 2 of `Mode`, so 128 configurations.
Nothing is proven for values outside the grid.

A parameter that is not listed keeps its default value.
Without a `parameters` entry, e.g. for an IP that has no parameters, there is a single configuration, named `default`.

The [`sv2lean`](usage.md#backends) backend is an exception: it proves an IP for all legal values of its parameters at once, and therefore does not use the `parameters` entry.
