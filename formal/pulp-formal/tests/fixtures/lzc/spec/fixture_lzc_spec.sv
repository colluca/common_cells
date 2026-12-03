// Copyright 2026 ETH Zurich and University of Bologna.
// Solderpad Hardware License, Version 0.51, see LICENSE for details.
// SPDX-License-Identifier: SHL-0.51

// Executable spec of the fixture_lzc test fixture.
module fixture_lzc_spec #(
  parameter int unsigned Width   = 4,
  parameter bit          Leading = 1'b0,
  localparam int unsigned CntWidth = fixture_pkg::cnt_width(Width)
) (
  input  logic [Width-1:0]    in_i,
  output logic [CntWidth-1:0] cnt_o,
  output logic                empty_o
);

  always_comb begin
    logic found;
    found   = 1'b0;
    cnt_o   = '0;
    empty_o = 1'b1;
    for (int unsigned i = 0; i < Width; i++) begin
      if (!found && in_i[Leading ? Width - 1 - i : i]) begin
        found   = 1'b1;
        cnt_o   = CntWidth'(i);
        empty_o = 1'b0;
      end
    end
  end

endmodule
