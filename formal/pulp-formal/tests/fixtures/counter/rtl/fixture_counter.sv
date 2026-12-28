// Copyright 2026 ETH Zurich and University of Bologna.
// Solderpad Hardware License, Version 0.51, see LICENSE for details.
// SPDX-License-Identifier: SHL-0.51

// A wrapping up-counter with an enable, a synchronous clear and an asynchronous reset.
module fixture_counter #(
  parameter int unsigned Width = 4
) (
  input  logic             clk_i,
  input  logic             rst_ni,
  input  logic             clr_i,
  input  logic             en_i,
  output logic [Width-1:0] q_o,
  // The count is at its maximum and enabled: it wraps around in the next cycle.
  output logic             wrap_o
);

  logic [Width-1:0] q_q;

  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      q_q <= '0;
    end else if (clr_i) begin
      q_q <= '0;
    end else if (en_i) begin
      q_q <= q_q + 1'b1;
    end
  end

  assign q_o    = q_q;
  assign wrap_o = en_i && !clr_i && (q_q == '1);

  // An assertion of the RTL, in full SVA, which no obligation depends on.
  counts: assert property (@(posedge clk_i) disable iff (!rst_ni)
                           (en_i && !clr_i) |=> q_o == $past(q_o) + 1'b1);

endmodule
