# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51

# Make targets of sv2lean itself, for a Makefile to include: its installation, its Lean
# package, its tests and its documentation. Nothing here knows the designs it translates.
#
# Inputs: SV2LEAN_BUILDDIR (default: build, next to the including Makefile), LAKE (lake), UV
# (uv) and SV2LEAN_PYTHON (3.12, the Python version uv installs sv2lean with).
# Outputs: SV2LEAN, the installed sv2lean, and the targets $(SV2LEAN_VENV)/installed,
# sv2lean_lean, sv2lean_test and sv2lean_docs.

SV2LEAN_DIR      := $(patsubst %/,%,$(dir $(abspath $(lastword $(MAKEFILE_LIST)))))
SV2LEAN_BUILDDIR ?= build
LAKE             ?= lake
UV               ?= uv
SV2LEAN_PYTHON   ?= 3.12

# sv2lean has a virtual environment of its own, made by uv with the dependencies locked in its
# uv.lock and sv2lean installed from its sources in editable mode. uv fetches the Python
# SV2LEAN_PYTHON if it is not installed. After a change of the dependencies in pyproject.toml,
# `uv lock` in $(SV2LEAN_DIR) updates uv.lock: the installation refuses a stale one.
SV2LEAN_VENV   := $(abspath $(SV2LEAN_BUILDDIR))/sv2lean-venv
SV2LEAN        := $(SV2LEAN_VENV)/bin/sv2lean
SV2LEAN_SYNC   := cd $(SV2LEAN_DIR) && UV_PROJECT_ENVIRONMENT=$(SV2LEAN_VENV) \
		  $(UV) sync -q --locked --python $(SV2LEAN_PYTHON)

$(SV2LEAN_VENV)/installed: $(SV2LEAN_DIR)/pyproject.toml $(SV2LEAN_DIR)/uv.lock
	$(SV2LEAN_SYNC) --extra test
	touch $@

# SVCore and ASIClib, built once in sv2lean's Lean package (fetches ASIClib the first time).
sv2lean_lean:
	cd $(SV2LEAN_DIR)/lean && $(LAKE) build

sv2lean_test: $(SV2LEAN_VENV)/installed sv2lean_lean
	cd $(SV2LEAN_DIR) && PATH="$(SV2LEAN_VENV)/bin:$$PATH" $(SV2LEAN_VENV)/bin/pytest

# The documentation (mkdocs.yml): the README and the reference of the Python package,
# generated from the docstrings, in $(SV2LEAN_BUILDDIR)/sv2lean_docs. Its links to files go to
# copies of them in the site; with SV2LEAN_DOCS_LOCAL=0, to GitHub instead.
$(SV2LEAN_VENV)/docs-installed: $(SV2LEAN_VENV)/installed
	$(SV2LEAN_SYNC) --extra test --extra docs
	touch $@

sv2lean_docs: $(SV2LEAN_VENV)/docs-installed
	cd $(SV2LEAN_DIR) && $(SV2LEAN_VENV)/bin/mkdocs build --strict \
		--site-dir $(abspath $(SV2LEAN_BUILDDIR))/sv2lean_docs

.PHONY: sv2lean_lean sv2lean_test sv2lean_docs
