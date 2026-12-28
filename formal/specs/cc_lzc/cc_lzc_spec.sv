// Copyright 2026 ETH Zurich and University of Bologna.
// Copyright and related rights are licensed under the Solderpad Hardware
// License, Version 0.51 (the "License"); you may not use this file except in
// compliance with the License. You may obtain a copy of the License at
// http://solderpad.org/licenses/SHL-0.51. Unless required by applicable law
// or agreed to in writing, software, hardware and materials distributed under
// this License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
// CONDITIONS OF ANY KIND, either express or implied. See the License for the
// specific language governing permissions and limitations under the License.

/// Canonical executable specification of `cc_lzc`.
///
/// This model is the single source of truth for the behaviour of `cc_lzc`. It is checked
/// against the RTL by pulp-formal (`formal/pulp-formal`) for the configurations listed in
/// `scope.yaml`.
/// It has the same ports as `cc_lzc`; every output is compared on every input, so it must
/// define every output bit for every input.
///
/// Behaviour:
/// - `empty_o` is set if and only if `in_i` contains no one.
/// - `cnt_o` is the number of zeros before the first one, counted from the MSB in
///   `LZC_LEADING_ZERO_CNT` mode and from the LSB in `LZC_TRAILING_ZERO_CNT` mode.
/// - For an all-zero input, `cnt_o` is `Width - 1` if `Width > 1`, and 1 if `Width == 1`.
module cc_lzc_spec import cc_pkg::*; #(
  parameter int unsigned Width = 2,
  parameter lzc_mode_e   Mode  = LZC_LEADING_ZERO_CNT,
  localparam int unsigned CntWidth = cc_pkg::idx_width(Width)
) (
  input  logic [Width-1:0]    in_i,
  output logic [CntWidth-1:0] cnt_o,
  output logic                empty_o
);

  // Legal configurations: at least one bit, and `Width` fits a positive `int`. SV tools read
  // range bounds as signed 32-bit values, so beyond that `[Width-1:0]` is not `Width` bits wide.
  initial begin
    legal_width: assume (Width > 0 && Width <= 32'h7FFF_FFFF);
  end

  // Input reordered so that bit 0 is the first bit to be counted.
  logic [Width-1:0] scan;

  always_comb begin
    for (int unsigned i = 0; i < Width; i++) begin
      scan[i] = (Mode == LZC_LEADING_ZERO_CNT) ? in_i[Width-1-i] : in_i[i];
    end
  end

  always_comb begin
    logic found;
    found   = 1'b0;
    cnt_o   = (Width == 1) ? CntWidth'(1) : CntWidth'(Width - 1);
    empty_o = 1'b1;
    for (int unsigned i = 0; i < Width; i++) begin
      if (!found && scan[i]) begin
        found   = 1'b1;
        cnt_o   = CntWidth'(i);
        empty_o = 1'b0;
      end
    end
  end

endmodule : cc_lzc_spec
