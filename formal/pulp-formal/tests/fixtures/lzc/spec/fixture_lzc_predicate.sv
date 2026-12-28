// Copyright 2026 ETH Zurich and University of Bologna.
// Solderpad Hardware License, Version 0.51, see LICENSE for details.
// SPDX-License-Identifier: SHL-0.51

// Predicate spec of the fixture_lzc test fixture: its assertions hold when `cnt_o` and
// `empty_o` are the correct outputs for `in_i`.
module fixture_lzc_predicate #(
  parameter int unsigned Width   = 4,
  parameter bit          Leading = 1'b0,
  localparam int unsigned CntWidth = fixture_pkg::cnt_width(Width)
) (
  input  logic [Width-1:0]    in_i,
  input  logic [CntWidth-1:0] cnt_o,
  input  logic                empty_o
);

  // The input in counting order: `scan[i]` is the `i`-th bit counted.
  logic [Width-1:0] scan;
  always_comb begin
    for (int unsigned i = 0; i < Width; i++) begin
      scan[i] = in_i[Leading ? Width - 1 - i : i];
    end
  end

  // `cnt_o` points at a one, and no one is counted before it.
  logic first_one;
  always_comb begin
    first_one = 1'b0;
    for (int unsigned i = 0; i < Width; i++) begin
      if (cnt_o == CntWidth'(i)) begin
        first_one = scan[i];
        for (int unsigned j = 0; j < i; j++) begin
          if (scan[j]) first_one = 1'b0;
        end
      end
    end
  end

  always_comb begin
    // `empty_o` is set if and only if there is no one.
    empty: assert (empty_o == (in_i == '0));
    // `cnt_o` points at the first one, or is 0 if there is none.
    count: assert ((in_i == '0) ? (cnt_o == '0) : first_one);
  end

endmodule
