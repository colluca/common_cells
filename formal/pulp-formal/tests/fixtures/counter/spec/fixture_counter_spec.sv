// Copyright 2026 ETH Zurich and University of Bologna.
// Solderpad Hardware License, Version 0.51, see LICENSE for details.
// SPDX-License-Identifier: SHL-0.51

// Executable spec of fixture_counter: the count, modulo 2**Width.
module fixture_counter_spec #(
  parameter int unsigned Width = 4
) (
  input  logic             clk_i,
  input  logic             rst_ni,
  input  logic             clr_i,
  input  logic             en_i,
  output logic [Width-1:0] q_o,
  output logic             wrap_o
);

  localparam logic [Width-1:0] Max = {Width{1'b1}};

  logic [Width-1:0] count;

  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) count <= '0;
    else if (clr_i) count <= '0;
    else if (en_i) count <= (count == Max) ? '0 : count + 1'b1;
  end

  assign q_o    = count;
  assign wrap_o = en_i && !clr_i && count == Max;

endmodule
