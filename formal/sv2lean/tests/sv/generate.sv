// Copyright 2026 ETH Zurich and University of Bologna.
// Solderpad Hardware License, Version 0.51, see LICENSE for details.
// SPDX-License-Identifier: SHL-0.51

// A chain of generated logic, and three modules that break the rules for generated logic. Their
// obligations are proven, and refuted, in `lean/Generate.lean`.

// The parity of `a`: bit `i+1` of the chain reads bit `i`.
module chain #(parameter int unsigned W = 4) (input logic [W-1:0] a, output logic y);
  logic [W:0] x;
  assign x[0] = 1'b0;
  for (genvar i = 0; i < W; i++) begin : g_chain
    assign x[i+1] = x[i] ^ a[i];
  end
  assign y = x[W];
endmodule

// Bit 0 of `y` has a driver in every iteration.
module two_drivers #(parameter int unsigned W = 2) (
  input logic [W-1:0] a, output logic [W-1:0] y
);
  for (genvar i = 0; i < W; i++) begin : g_bits
    assign y[i] = a[i];
    assign y[0] = a[i];
  end
endmodule

// Each bit of `y` reads the other.
module comb_loop #(parameter int unsigned W = 2) (output logic [W-1:0] y);
  for (genvar i = 0; i < W; i++) begin : g_bits
    assign y[i] = y[W-1-i];
  end
endmodule

// The last iteration drives a bit beyond `y`.
module beyond #(parameter int unsigned W = 2) (
  input logic [W-1:0] a, output logic [W-1:0] y
);
  for (genvar i = 0; i < W; i++) begin : g_bits
    assign y[i+1] = a[i];
  end
endmodule
