// Copyright 2026 ETH Zurich and University of Bologna.
// Solderpad Hardware License, Version 0.51, see LICENSE for details.
// SPDX-License-Identifier: SHL-0.51

// Picks the bits `sel_i` and `sel_i + 1` of `d_i` into `z_o[0]` and `z_o[1]`, with two
// instances of fixture_pick. The upper bit is 0 where it is past the end of `d_i`.
module fixture_pick_pair #(
  parameter int unsigned Width = 3
) (
  input  logic [Width-1:0] d_i,
  input  logic [1:0]       sel_i,
  output logic [1:0]       z_o
);

  logic       hi_valid, hi;
  logic [1:0] sel_hi;

  assign hi_valid = int'(sel_i) + 1 < Width;
  // Kept within `d_i`, as fixture_pick requires.
  assign sel_hi = hi_valid ? sel_i + 2'd1 : 2'd0;

  fixture_pick #(.Width(Width)) i_lo (.d_i(d_i), .sel_i(sel_i), .z_o(z_o[0]));
  fixture_pick #(.Width(Width)) i_hi (.d_i(d_i), .sel_i(sel_hi), .z_o(hi));

  assign z_o[1] = hi_valid ? hi : 1'b0;

endmodule
