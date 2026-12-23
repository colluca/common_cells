# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""sv2lean: translate parametric SystemVerilog into Lean programs and the propositions to prove.

Parameters stay free: a module becomes a family of Lean functions indexed by its parameters,
of their declared SV types. The documentation, including the supported subset and the rules of
the translation, is in `formal/sv2lean/docs/`; README.md says how to build and browse it.
"""

from importlib.metadata import version

__version__ = version('sv2lean')
