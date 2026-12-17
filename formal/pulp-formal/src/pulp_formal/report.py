# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""Obligation statuses, overall claims, and the report of a run."""

import datetime
import json
import time
from pathlib import Path

from .scope import configurations

# Status of a single obligation. Only PROVEN counts towards a claim.
PROVEN = 'PROVEN'            # established by the runner's method
FAILED = 'FAILED'            # a valid counterexample exists
TIMEOUT = 'TIMEOUT'          # the tool ran out of time
UNKNOWN = 'UNKNOWN'          # the tool could not decide
UNSUPPORTED = 'UNSUPPORTED'  # outside the fragment this runner can check soundly
ERROR = 'ERROR'              # invalid run or tool failure
MISSING = 'MISSING'          # expected but not run

# Overall claims, derived only by `Report.claim`.
VERIFIED = 'VERIFIED_FOR_DECLARED_CONFIGURATIONS'
PARTIAL = 'PARTIALLY_VERIFIED'
UNVERIFIED = 'UNVERIFIED'
# The claim of an RTL-as-spec IP whose obligations are all proven: its RTL is a valid spec
# for every declared configuration. Nothing was proven against it, so it is not "verified".
RTL_AS_SPEC = 'RTL_AS_SPEC_FOR_DECLARED_CONFIGURATIONS'

# The claims for which every declared obligation is proven.
ACCEPTED = (VERIFIED, RTL_AS_SPEC)


class Report:
    """The result of one run: what was asked for, and the status of every obligation.

    The claim and its blockers are derived from the scope and the obligations, never set
    directly.
    """

    def __init__(self, tools, dut=None):
        # The DUT is named on the command line, so a run whose scope fails to load names it too.
        self.dut = dut
        self.generated_at = datetime.datetime.now(datetime.timezone.utc).isoformat()
        # The run on the IP starts with its report.
        self.started = time.monotonic()
        self.tools = tools
        self.scope = None
        self.obligations = []

    def set_scope(self, scope, error=None):
        """Record the loaded scope or, if `scope` is None, the error that prevented
        loading it."""
        self.scope = scope
        status, detail = (ERROR, error) if scope is None else (PROVEN, 'scope valid')
        self.obligations.append({'id': 'scope', 'status': status, 'detail': detail})

    def add(self, obligations):
        self.obligations.extend(obligations)

    @property
    def ip(self):
        return self.scope['dut'] if self.scope else self.dut

    @property
    def rtl_as_spec(self):
        return bool(self.scope) and self.scope['spec_kind'] == 'rtl'

    @property
    def scope_ok(self):
        return any(o['id'] == 'scope' and o['status'] == PROVEN for o in self.obligations)

    @property
    def proven_configurations(self):
        configs = {o['config'] for o in self.obligations if o.get('config')}
        failing = {o['config'] for o in self.obligations
                   if o.get('config') and o['status'] != PROVEN}
        return sorted(configs - failing)

    @property
    def blockers(self):
        """Reasons why some declared obligation is not proven; empty if all are, i.e. if
        the claim is one of ACCEPTED."""
        blockers = []
        if not self.scope_ok:
            blockers.append('scope is invalid')
        counts = {}
        for o in self.obligations:
            if o['status'] != PROVEN:
                counts[o['status']] = counts.get(o['status'], 0) + 1
        if counts:
            blockers.append('{} obligations not proven: {}'.format(sum(counts.values()), counts))
        return blockers

    @property
    def claim(self):
        # An RTL-as-spec IP is never "verified", not even in part.
        if not self.blockers:
            return RTL_AS_SPEC if self.rtl_as_spec else VERIFIED
        if self.scope_ok and self.proven_configurations and not self.rtl_as_spec:
            return PARTIAL
        return UNVERIFIED

    def domain(self):
        """The parameter values of the scope, and the configurations proven."""
        return {
            'parameters': self.scope['parameters'],
            'declared_configurations': len(list(configurations(self.scope))),
            'proven_configurations': self.proven_configurations,
        }

    def to_dict(self):
        d = {'generated_at': self.generated_at,
             'tools': self.tools, 'ip': self.ip, 'claim': self.claim,
             'blockers': self.blockers,
             # Wall-clock seconds of the run on the IP, up to its report.
             'wall_time': round(time.monotonic() - self.started, 1)}
        if self.scope:
            d['spec'] = {'module': self.scope['spec'], 'kind': self.scope['spec_kind']}
            d['domain'] = self.domain()
        d['obligations'] = self.obligations
        return d

    def write(self, path):
        path = Path(path)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(self.to_dict(), indent=2) + '\n')

    def print_summary(self, path):
        counts = {}
        for o in self.obligations:
            counts[o['status']] = counts.get(o['status'], 0) + 1
        print('{}: {}'.format(self.ip, self.claim))
        print('  obligations:   {}'.format(', '.join('{} {}'.format(v, k)
                                                     for k, v in sorted(counts.items()))))
        if self.scope:
            d = self.domain()
            print('  spec: {} ({})'.format(self.scope['spec'], self.scope['spec_kind']))
            print('  configurations proven: {} of {} declared'.format(
                len(d['proven_configurations']), d['declared_configurations']))
            print('  parameters: {}'.format('; '.join(
                '{} {}'.format(n, _describe(v)) for n, v in d['parameters'].items()) or 'none'))
        for b in self.blockers:
            print('  blocker: {}'.format(b))
        for o in self.obligations:
            if o['status'] not in (PROVEN, MISSING):
                print('  {} {}: {}'.format(o['status'], o['id'], o.get('detail', '')[:300]))
        print('  report: {}'.format(path))


def _describe(param):
    if isinstance(param, dict):
        return '{}..{}'.format(*param['range'])
    return ', '.join(str(v) for v in param)
