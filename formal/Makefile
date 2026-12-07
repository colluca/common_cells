# Copyright 2019 ETH Zurich and University of Bologna.
#
# Copyright and related rights are licensed under the Solderpad Hardware
# License, Version 0.51 (the "License"); you may not use this file except in
# compliance with the License. You may obtain a copy of the License at
# http://solderpad.org/licenses/SHL-0.51. Unless required by applicable law
# or agreed to in writing, software, hardware and materials distributed under
# this License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
# CONDITIONS OF ANY KIND, either express or implied. See the License for the
# specific language governing permissions and limitations under the License.

# Authors:
# - Robert Balas <balasr@iis.ee.ethz.ch>
# - Philippe Sauter <phsauter@iis.ee.ethz.ch>
#
# Description: Formal Verification Targets
# Dispatch SymbiYosys proof runs for common_cells formal properties, including
# reset-controller half and composed CDC clear-sequencing checks.

YOSYS	?= yosys
SBY	?= sby
BENDER	?= bender
RM	?= rm -rf
PYTHON	?= python3

# SymbiYosys runs the Yosys named in its YOSYS environment variable. Ours may include a
# host wrapper, e.g. `oseda yosys`, and `oseda` does not exist inside the container where
# SymbiYosys runs. So YOSYS is kept out of the recipes' environment, and SymbiYosys uses
# its own Yosys. $(YOSYS) still expands in recipes as usual.
unexport YOSYS

FORMAL_BUILDDIR ?= build
FORMAL_FLIST := $(FORMAL_BUILDDIR)/formal.flist

# IPs checked by pulp-formal.
SPEC_IPS    := cc_lzc cc_heaviside cc_boxcar cc_onehot cc_popcount cc_binary_to_gray \
	       cc_gray_to_binary cc_ecc_encode cc_stream_join cc_stream_join_dynamic
SPEC_CHECKS := $(addsuffix .check,$(SPEC_IPS))

all: fifo.check counter.check fall_through_register.check \
	cdc_reset_ctrlr_half.check cdc_reset_ctrlr_composed.check ecc.check $(SPEC_CHECKS)

$(FORMAL_BUILDDIR):
	mkdir -p $@

$(FORMAL_FLIST): ../Bender.yml ../Bender.lock cc_cdc_reset_ctrlr_half_properties.sv \
		cc_cdc_reset_ctrlr_properties.sv | $(FORMAL_BUILDDIR)
	cd .. && $(BENDER) checkout
	cd .. && $(BENDER) script flist-plus -t formal > formal/$@

fifo.check: fifo.sby ../src/cc_fifo.sv cc_fifo_properties.sv
	$(SBY) -f $<
	touch $@

# delta_counter.check: delta_counter.sby ../src/cc_delta_counter.sv cc_delta_counter_properties.sv
#	$(SBY) -f $<
#	touch $@

counter.check: counter.sby ../src/cc_counter.sv ../src/cc_delta_counter.sv cc_counter_properties.sv
	$(SBY) -f $<
	touch $@

fall_through_register.check: fall_through_register.sby ../src/cc_fall_through_register.sv \
				../src/cc_fifo.sv
	$(SBY) -f $<
	touch $@

# pulp-formal is installed from its source directory, in editable mode, into its own
# virtual environment with the dependencies declared in its pyproject.toml. Edits to its
# sources take effect without reinstalling.
PULP_FORMAL_DIR  := pulp-formal
PULP_FORMAL_VENV := $(abspath $(FORMAL_BUILDDIR))/pulp-formal-venv
PULP_FORMAL      := $(PULP_FORMAL_VENV)/bin/pulp-formal

$(PULP_FORMAL_VENV)/installed: $(PULP_FORMAL_DIR)/pyproject.toml | $(FORMAL_BUILDDIR)
	$(PYTHON) -m venv $(PULP_FORMAL_VENV)
	$(PULP_FORMAL_VENV)/bin/pip install -q --upgrade pip
	$(PULP_FORMAL_VENV)/bin/pip install -q -e '$(PULP_FORMAL_DIR)[test]'
	touch $@

$(SPEC_CHECKS): %.check: $(FORMAL_FLIST) $(PULP_FORMAL_VENV)/installed | $(FORMAL_BUILDDIR)
	$(PULP_FORMAL) prove $* --scope $*/scope.yaml --flist $(FORMAL_FLIST) \
		--yosys "$(YOSYS)" --sby "$(SBY)" --builddir $(FORMAL_BUILDDIR)

spec_checks: $(SPEC_CHECKS)

# Changes since REVIEW_BASE that need manual review of the canonical spec of an IP.
# REVIEW_HEAD is a revision, or empty for the working tree, with its staged, unstaged and
# untracked changes.
REVIEW_BASE   ?= origin/master
REVIEW_HEAD   ?=
REVIEW_FORMAT ?= text
SPEC_REVIEWS  := $(addsuffix .review,$(SPEC_IPS))

$(SPEC_REVIEWS): %.review: $(PULP_FORMAL_VENV)/installed
	$(PULP_FORMAL) review $* --scope $*/scope.yaml --base $(REVIEW_BASE) \
		$(if $(REVIEW_HEAD),--head $(REVIEW_HEAD)) --format $(REVIEW_FORMAT)

spec_review: $(SPEC_REVIEWS)

# Tests of pulp-formal itself, with the same tool commands as the proofs. YOSYS is passed
# explicitly, as it is not exported to recipes (see above).
pulp_formal_test: $(PULP_FORMAL_VENV)/installed
	cd $(PULP_FORMAL_DIR) && YOSYS="$(YOSYS)" SBY="$(SBY)" $(PULP_FORMAL_VENV)/bin/pytest

cdc_reset_ctrlr_half.check: $(FORMAL_BUILDDIR)/cdc_reset_ctrlr_half.check

$(FORMAL_BUILDDIR)/cdc_reset_ctrlr_half.check: cdc_reset_ctrlr_half.sby $(FORMAL_FLIST) | \
				$(FORMAL_BUILDDIR)
	$(SBY) -f -d $(FORMAL_BUILDDIR)/cdc_reset_ctrlr_half $<
	touch $@

cdc_reset_ctrlr_composed.check: $(FORMAL_BUILDDIR)/cdc_reset_ctrlr_composed.check

$(FORMAL_BUILDDIR)/cdc_reset_ctrlr_composed.check: cdc_reset_ctrlr_composed.sby $(FORMAL_FLIST) | \
				$(FORMAL_BUILDDIR)
	$(SBY) -f -d $(FORMAL_BUILDDIR)/cdc_reset_ctrlr_composed $<
	touch $@

ecc.check: $(FORMAL_BUILDDIR)/ecc.check

# The full parametrization sweep is deliberately not part of `all`; run it with
# `sby -f ecc.sby sweep`.
$(FORMAL_BUILDDIR)/ecc.check: ecc.sby ../src/cc_pkg.sv ../src/cc_ecc_encode.sv \
				../src/cc_ecc_decode.sv cc_ecc_properties.sv cc_ecc_formal.sv \
				| $(FORMAL_BUILDDIR)
	$(SBY) -f -d $(FORMAL_BUILDDIR)/ecc_prove $< prove
	$(SBY) -f -d $(FORMAL_BUILDDIR)/ecc_cover $< cover
	touch $@

.PHONY: all clean pulp_formal_test spec_checks spec_review fifo.check counter.check fall_through_register.check \
	cdc_reset_ctrlr_half.check cdc_reset_ctrlr_composed.check ecc.check $(SPEC_CHECKS) \
	$(SPEC_REVIEWS)
clean:
	$(RM) $(FORMAL_BUILDDIR)
	$(RM) fifo.check fifo/
#	$(RM) -r delta_counter.check delta_counter/
	$(RM) counter.check counter/
	$(RM) fall_through_register.check fall_through_register/
	$(RM) cdc_reset_ctrlr_half.check cdc_reset_ctrlr_half/
	$(RM) cdc_reset_ctrlr_composed.check cdc_reset_ctrlr_composed/
