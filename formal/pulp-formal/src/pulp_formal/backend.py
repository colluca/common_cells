# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""The proof backends: the tools that prove the models of a configuration (`models.py`).

The design, the obligations, the models, the statuses and the claim are shared by all
backends. A backend reads the sources and the top module of each model with its own tool,
applies the roles of the model, proves its theorem, and maps the result to a status. A result
is a dict with `status`, `detail` and `evidence`.
"""

# The backend used unless another is chosen.
DEFAULT = 'yosys'
NAMES = ('yosys', 'jasper')


class Backend:
    """The interface of a backend."""

    name = ''
    fragments = ()  # the fragments of the scopes it checks; `prove` skips the IPs of others

    def versions(self, tools):
        """{tool: version} of its tools, for the report."""
        raise NotImplementedError

    def prove(self, job, design, checks, proofs):
        """{model name: result} of the models.Model `checks`, which check the spec, and
        `proofs`. The results of the proofs count only if every check is proven, so a backend
        may leave them out if one is not."""
        raise NotImplementedError


def get(name):
    """The backend called `name`."""
    if name == 'yosys':
        from .yosys_backend import YosysBackend
        return YosysBackend()
    if name == 'jasper':
        from .jasper_backend import JasperBackend
        return JasperBackend()
    raise ValueError('unknown backend {}'.format(name))
