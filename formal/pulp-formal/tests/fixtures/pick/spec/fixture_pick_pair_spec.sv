// Copyright 2026 ETH Zurich and University of Bologna.
// Solderpad Hardware License, Version 0.51, see LICENSE for details.
// SPDX-License-Identifier: SHL-0.51

// Executable spec of the fixture_pick_pair test fixture, with an input domain.
module fixture_pick_pair_spec #(
  parameter int unsigned Width = 3
) (
  input  logic [Width-1:0] d_i,
  input  logic [1:0]       sel_i,
  output logic [1:0]       z_o
);

  // The domain: the lower bit is within `d_i`.
  always_comb legal_sel: assume (sel_i < Width);

  always_comb begin
    z_o[0] = d_i[sel_i];
    z_o[1] = (int'(sel_i) + 1 < Width) ? d_i[int'(sel_i) + 1] : 1'b0;
  end

endmodule
