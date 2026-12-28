# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""The proof backends: the tools that prove the harnesses of a configuration (`harnesses.py`).

The design, the obligations, the harnesses, the statuses and the claim are shared by all
backends. A backend reads the sources and the top module of each harness with its own tool,
applies the roles of the harness, proves its theorem, and maps the result to a status. A result
is a dict with `status`, `detail` and `evidence`.
"""

# The backend used unless another is chosen.
DEFAULT = 'yosys'
NAMES = ('yosys', 'jasper', 'sv2lean')

# The bindings of the parameters of a harness.
CONCRETE = 'concrete'   # the values of one configuration of the scope
FREE = 'free'           # every value of their declared types


class Backend:
    """The interface of a backend."""

    name = ''
    fragments = ()  # the fragments of the scopes it checks; `prove` skips the IPs of others
    binding = CONCRETE
    # fragment(job, design): the result of the `fragment` obligation, for a backend whose tool
    # must decide it (e.g. whether it can translate the designs); None to use
    # `frontend.fragment`, which has the same signature.
    fragment = None

    def versions(self, **job_options):
        """{tool: version} of its tools, for the report, from `job_options`: the keyword
        arguments of a `gate.Job`."""
        raise NotImplementedError

    def prove(self, job, design, checks, proofs):
        """(results, coverage): {harness name: result} of the harnesses.Harness `checks`, which check
        the spec, and `proofs`, and what the proofs of the job cover, for the report. The
        results of the proofs count only if every check is proven, so a backend may leave them
        out if one is not. A backend that binds the parameters to the values of a
        configuration gives no coverage (None): the configuration says what is covered."""
        raise NotImplementedError


def get(name):
    """The backend called `name`."""
    if name == 'yosys':
        from .yosys_backend import YosysBackend
        return YosysBackend()
    if name == 'jasper':
        from .jasper_backend import JasperBackend
        return JasperBackend()
    if name == 'sv2lean':
        from .lean_backend import LeanBackend
        return LeanBackend()
    raise ValueError('unknown backend {}'.format(name))
