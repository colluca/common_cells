# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51

# Make targets of pulp-formal itself, for a Makefile to include: its installation, its tests
# and its documentation. Nothing here knows the IPs it checks.
#
# Inputs: PULP_FORMAL_BUILDDIR (default: build, next to the including Makefile), UV (uv),
# PULP_FORMAL_PYTHON (3.12, the Python version uv installs pulp-formal with), BACKEND (yosys,
# jasper or sv2lean; yosys), the tool commands YOSYS, SBY and JASPER, and for BACKEND=sv2lean,
# SV2LEAN, the sv2lean to run (otherwise the one on PATH), with its Lean package built.
# Outputs: PULP_FORMAL, the installed pulp-formal, and the targets
# $(PULP_FORMAL_VENV)/installed, pulp_formal_test and pulp_formal_docs.

PULP_FORMAL_DIR      := $(patsubst %/,%,$(dir $(abspath $(lastword $(MAKEFILE_LIST)))))
PULP_FORMAL_BUILDDIR ?= build
UV                   ?= uv
PULP_FORMAL_PYTHON   ?= 3.12
BACKEND              ?= yosys
YOSYS                ?= yosys
SBY                  ?= sby
JASPER               ?= jg

# pulp-formal is installed by uv from its source directory, in editable mode, into its own
# virtual environment with the dependencies locked in its uv.lock. Edits to its sources take
# effect without reinstalling. uv fetches the Python PULP_FORMAL_PYTHON if it is not
# installed. After a change of the dependencies in pyproject.toml, `uv lock` in
# $(PULP_FORMAL_DIR) updates uv.lock: the installation refuses a stale one.
PULP_FORMAL_VENV := $(abspath $(PULP_FORMAL_BUILDDIR))/pulp-formal-venv
PULP_FORMAL      := $(PULP_FORMAL_VENV)/bin/pulp-formal
PULP_FORMAL_SYNC := cd $(PULP_FORMAL_DIR) && UV_PROJECT_ENVIRONMENT=$(PULP_FORMAL_VENV) \
		    $(UV) sync -q --locked --python $(PULP_FORMAL_PYTHON) --no-default-groups

$(PULP_FORMAL_VENV)/installed: $(PULP_FORMAL_DIR)/pyproject.toml $(PULP_FORMAL_DIR)/uv.lock
	$(PULP_FORMAL_SYNC) --extra test --extra plot
	touch $@

# Tests of pulp-formal, with the backend BACKEND and the same tool commands as the proofs.
# The tool commands are passed explicitly, as an including Makefile may not export them. The
# sv2lean backend's tests find sv2lean on PATH.
pulp_formal_test: $(PULP_FORMAL_VENV)/installed
	cd $(PULP_FORMAL_DIR) && YOSYS="$(YOSYS)" SBY="$(SBY)" JASPER="$(JASPER)" \
		PATH="$(if $(SV2LEAN),$(dir $(SV2LEAN)):)$$PATH" \
		$(PULP_FORMAL_VENV)/bin/pytest --backend $(BACKEND)

# The documentation (mkdocs.yml): the pages in docs/ and the reference of the Python package,
# generated from the docstrings, in $(PULP_FORMAL_BUILDDIR)/pulp_formal_docs. Its links to files
# go to copies of them in the site; with PULP_FORMAL_DOCS_LOCAL=0, to GitHub instead.
$(PULP_FORMAL_VENV)/docs-installed: $(PULP_FORMAL_VENV)/installed
	$(PULP_FORMAL_SYNC) --extra test --extra plot --extra docs
	touch $@

pulp_formal_docs: $(PULP_FORMAL_VENV)/docs-installed
	cd $(PULP_FORMAL_DIR) && $(PULP_FORMAL_VENV)/bin/mkdocs build --strict \
		--site-dir $(abspath $(PULP_FORMAL_BUILDDIR))/pulp_formal_docs

.PHONY: pulp_formal_test pulp_formal_docs
