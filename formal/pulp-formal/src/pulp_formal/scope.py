# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""Loading and validation of the scope of an IP: its `scope.yaml`, its sources, and the
configurations it declares."""

import itertools
import json
from pathlib import Path

import fastjsonschema
import yaml

# The structure of a scope file.
SCHEMA = json.loads(Path(__file__).with_name('scope.schema.json').read_text())


class ScopeError(Exception):
    """The scope is invalid."""


def parse_scope(text):
    """Validate the text of a scope file; returns the scope, with the defaults of omitted
    fields filled in."""
    try:
        # An empty file, e.g. one with only comments, is a scope with every field omitted.
        data = yaml.safe_load(text)
        scope = fastjsonschema.validate(SCHEMA, {} if data is None else data)
    except yaml.YAMLError as e:
        raise ScopeError('invalid YAML: {}'.format(e))
    except fastjsonschema.JsonSchemaValueException as e:
        raise ScopeError(e.message)
    _check_parameters(scope)
    return scope


def load_scope(path, flist, dut, spec=None):
    """Read and validate the scope file `path` of the DUT module `dut`. The sources of the
    DUT and of its spec module `spec` (default: `<dut>_spec`) are read from `flist`, a
    slang command file. An RTL-as-spec DUT is its own spec module."""
    scope = parse_scope(Path(path).read_text())
    if scope['spec_kind'] == 'rtl':
        if spec not in (None, dut):
            raise ScopeError('spec_kind rtl: the DUT is its own spec, so no other spec '
                             'module ({}) can be given'.format(spec))
        spec = dut
    flist = Path(flist).resolve()
    if not flist.is_file():
        raise ScopeError('{}: file list does not exist'.format(flist))
    scope.update(dut=dut, spec=spec or dut + '_spec', flist=flist,
                 scope_path=Path(path).resolve())
    return scope


def _check_parameters(scope):
    """Every range has at least one value."""
    for name, param in scope['parameters'].items():
        if isinstance(param, dict):
            lo, hi = param['range']
            if lo > hi:
                raise ScopeError('scope.parameters.{}: empty range [{}, {}]'.format(name, lo, hi))


def values(param):
    """The values of a parameter: its list, or its inclusive range expanded."""
    if isinstance(param, list):
        return param
    lo, hi = param['range']
    return list(range(lo, hi + 1))


def configurations(scope):
    # Sorted so that configuration IDs do not depend on the key order in scope.yaml.
    names = sorted(scope['parameters'])
    for combo in itertools.product(*(values(scope['parameters'][n]) for n in names)):
        yield dict(zip(names, combo))


# The ID and directory name of the single configuration of a scope without parameters.
DEFAULT_CONFIG = 'default'


def config_id(cfg):
    return ','.join('{}={}'.format(k, v) for k, v in cfg.items()) or DEFAULT_CONFIG


def config_dirname(cfg):
    return '_'.join('{}-{}'.format(k, v) for k, v in cfg.items()) or DEFAULT_CONFIG
