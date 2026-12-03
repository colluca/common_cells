# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""Entry point for `python -m pulp_formal`."""

import sys

from .cli import main

sys.exit(main())
