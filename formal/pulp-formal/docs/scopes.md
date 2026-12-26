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

`parameters` is optional, and determines which configurations of the IP are tested.
Every combination of parameter values is one configuration.
Unknown keys are an error, so no part of the scope is silently ignored.
A parameter that is not listed keeps its default value, and a scope without parameters, e.g. for an IP that has none, has a single configuration, named `default`.
