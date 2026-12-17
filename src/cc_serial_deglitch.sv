// Copyright 2026 ETH Zurich and University of Bologna.
// Copyright and related rights are licensed under the Solderpad Hardware
// License, Version 0.51 (the "License"); you may not use this file except in
// compliance with the License. You may obtain a copy of the License at
// http://solderpad.org/licenses/SHL-0.51. Unless required by applicable law
// or agreed to in writing, software, hardware and materials distributed under
// this License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
// CONDITIONS OF ANY KIND, either express or implied. See the License for the
// specific language governing permissions and limitations under the License.

// Authors:
// - Philippe Sauter <phsauter@iis.ee.ethz.ch>
//
// Description: Serial Line Deglitcher
// Update output only after d_i has remained stable for Threshold cycles.
// The output q_o changes to the current level of d_i only after
// d_i has remained stable at that level for at least
// Threshold consecutive enabled (en_i) clock cycles.
// restart_i synchronously resets the history and immediately sets q_o to current d_i.
// clr_i synchronously resets all state (history and output) to their reset values.

`include "common_cells/registers.svh"
`include "common_cells/assertions.svh"

module cc_serial_deglitch #(
    parameter int unsigned Threshold = 4
)(
    input  logic clk_i,     // Clock
    input  logic rst_ni,    // Asynchronous reset active low
    input  logic clr_i,     // Synchronous clear active high
    input  logic restart_i,
    input  logic en_i,
    input  logic d_i,
    output logic q_o
);
    localparam int unsigned CntWidth = cc_pkg::idx_width(Threshold + 1);

    logic [CntWidth-1:0] count_q;
    logic                mismatch, stable_edge;
    logic                count_en, count_clear;
    logic                q_d;

    assign mismatch = (d_i != q_o);

    // Update on the Threshold-th consecutive mismatch.
    assign stable_edge = en_i && mismatch && (count_q == CntWidth'(Threshold - 1));
    // Clear if signal is not different/stable or when updating the output.
    assign count_clear = clr_i || restart_i || (en_i && !mismatch) || stable_edge;
    assign count_en    = en_i && mismatch && !stable_edge;

    // Counts the consecutive enabled cycles in which d_i differs from q_o.
    cc_counter #(
        .Width (CntWidth)
    ) i_mismatch_counter (
        .clk_i,
        .rst_ni,
        .clr_i      (count_clear),
        .en_i       (count_en),
        .load_i     (1'b0),
        .down_i     (1'b0),
        .d_i        ('0),
        .q_o        (count_q),
        .overflow_o ()
    );

    assign q_d = (restart_i || stable_edge) ? d_i : q_o;

    `FFARNC(q_o, q_d, clr_i, 1'b0, clk_i, rst_ni)

`ifndef COMMON_CELLS_ASSERTS_OFF
    `ASSERT_INIT(ThresholdGtZero, Threshold >= 1, "cc_serial_deglitch: Threshold must be >= 1")
`endif

endmodule
