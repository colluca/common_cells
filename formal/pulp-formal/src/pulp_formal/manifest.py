# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""Loading of a manifest: the list of IPs that `prove` and `review` run on in one call.

A manifest is a YAML file with a single key, `ips`, which lists one entry per IP:

    ips:
      - dut: cc_lzc                 # the DUT module, as given to `prove` and `review`
        scope: cc_lzc/scope.yaml    # its scope file, relative to the manifest
        spec: cc_lzc_spec           # optional: the spec module, as `--spec`

Unknown keys are an error, as in a scope, so no part of the manifest is silently ignored.
"""

from pathlib import Path

import yaml

ENTRY_KEYS = {'dut', 'scope', 'spec'}
REQUIRED_KEYS = {'dut', 'scope'}


class ManifestError(Exception):
    """The manifest cannot be read, or is not valid."""


def load_manifest(path):
    """The entries of the manifest `path`, in order: dicts with the keys `dut`, `scope`
    (an absolute path) and `spec` (None if omitted)."""
    path = Path(path).resolve()
    try:
        data = yaml.safe_load(path.read_text())
    except (OSError, yaml.YAMLError) as e:
        raise ManifestError('{}: {}'.format(path, e))
    if not isinstance(data, dict) or set(data) != {'ips'}:
        raise ManifestError('{}: expected a mapping with the single key `ips`'.format(path))
    if not isinstance(data['ips'], list) or not data['ips']:
        raise ManifestError('{}: `ips` must be a non-empty list'.format(path))
    entries, seen = [], set()
    for i, entry in enumerate(data['ips']):
        where = '{}: ips[{}]'.format(path, i)
        if not isinstance(entry, dict):
            raise ManifestError('{}: expected a mapping'.format(where))
        unknown = set(entry) - ENTRY_KEYS
        if unknown:
            raise ManifestError('{}: unknown keys {}'.format(where, sorted(unknown)))
        missing = REQUIRED_KEYS - set(entry)
        if missing:
            raise ManifestError('{}: missing keys {}'.format(where, sorted(missing)))
        for key, value in entry.items():
            if not isinstance(value, str) or not value:
                raise ManifestError('{}.{}: expected a non-empty string'.format(where, key))
        # The DUT names its build directory, so two entries for it would overwrite each other.
        if entry['dut'] in seen:
            raise ManifestError('{}: duplicate DUT {}'.format(where, entry['dut']))
        seen.add(entry['dut'])
        entries.append({'dut': entry['dut'], 'scope': path.parent / entry['scope'],
                        'spec': entry.get('spec')})
    return entries
