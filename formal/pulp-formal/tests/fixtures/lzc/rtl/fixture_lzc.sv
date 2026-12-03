// Copyright 2026 ETH Zurich and University of Bologna.
// Solderpad Hardware License, Version 0.51, see LICENSE for details.
// SPDX-License-Identifier: SHL-0.51

module fixture_lzc #(
  parameter int unsigned Width   = 4,
  parameter bit          Leading = 1'b0,
  localparam int unsigned CntWidth = fixture_pkg::cnt_width(Width)
) (
  input  logic [Width-1:0]    in_i,
  output logic [CntWidth-1:0] cnt_o,
  output logic                empty_o
);

  if (Width == 1) begin : gen_one
    assign cnt_o   = 1'b0;
    assign empty_o = ~in_i[0];
  end else begin : gen_wide
    // Scan from the far end, so that the last hit is the first one.
    always_comb begin
      cnt_o = '0;
      for (int i = int'(Width) - 1; i >= 0; i--) begin
        if (in_i[Leading ? int'(Width) - 1 - i : i]) cnt_o = CntWidth'(i);
      end
    end
    assign empty_o = ~|in_i;
  end

endmodule
