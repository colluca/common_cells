// Copyright 2018 ETH Zurich and University of Bologna.
// Copyright and related rights are licensed under the Solderpad Hardware
// License, Version 0.51 (the "License"); you may not use this file except in
// compliance with the License. You may obtain a copy of the License at
// http://solderpad.org/licenses/SHL-0.51. Unless required by applicable law
// or agreed to in writing, software, hardware and materials distributed under
// this License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
// CONDITIONS OF ANY KIND, either express or implied. See the License for the
// specific language governing permissions and limitations under the License.

// Author: Igor Loi - University of Bologna
// Author: Florian Zaruba, ETH Zurich
// Date: 12.11.2017
// Description: 8-bit LFSR

`include "common_cells/assertions.svh"

/// 8-bit linear feedback shift register, choosing a refill way.
///
/// A Fibonacci LFSR with XNOR feedback from taps {7, 3, 2, 1}, shifting left. It is `cc_lfsr`
/// with the state bit-reversed and inverted, so the XNOR LFSR's lockup state, all-ones, is
/// `cc_lfsr`'s all-zero state, and Seed must not be all-ones.
module cc_lfsr_8bit #(
  parameter logic [7:0] Seed  = '0,
  parameter int unsigned Width = 8
) (
  input  logic                     clk_i,  // Clock
  input  logic                     rst_ni, // Asynchronous reset active low
  input  logic                     clr_i,  // Synchronous clear active high
  input  logic                     en_i,
  output logic [        Width-1:0] refill_way_oh_o,
  output logic [$clog2(Width)-1:0] refill_way_bin_o
);

  localparam int unsigned LogWidth = $clog2(Width);
  localparam logic [7:0] RstVal = {<<{~Seed}};

  logic [7:0] lfsr, state;

  cc_lfsr #(
    .LfsrWidth     (8),
    .OutWidth      (8),
    .RstVal        (RstVal),
    .CipherLayers  (0),
    .Implementation(cc_pkg::LFSR_FIBONACCI),
    .Mask          (8'h8E)
  ) i_cc_lfsr (
    .clk_i,
    .rst_ni,
    .clr_i,
    .en_i,
    .out_o(lfsr)
  );

  assign state = {<<{~lfsr}};

  always_comb begin
    refill_way_oh_o = '0;
    refill_way_oh_o[state[LogWidth-1:0]] = 1'b1;
    refill_way_bin_o = state;
  end

`ifndef COMMON_CELLS_ASSERTS_OFF
  `ASSERT_INIT(width_gt_8, Width <= 8, "Width needs to be less than 8 because of the 8-bit LFSR")
`endif

endmodule
