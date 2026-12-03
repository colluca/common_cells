// Copyright 2026 ETH Zurich and University of Bologna.
// Copyright and related rights are licensed under the Solderpad Hardware
// License, Version 0.51 (the "License"); you may not use this file except in
// compliance with the License. You may obtain a copy of the License at
// http://solderpad.org/licenses/SHL-0.51. Unless required by applicable law
// or agreed to in writing, software, hardware and materials distributed under
// this License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
// CONDITIONS OF ANY KIND, either express or implied. See the License for the
// specific language governing permissions and limitations under the License.

/// Canonical executable specification of `cc_gray_to_binary`.
///
/// Behaviour:
/// - `z_o` is the position, counting from 0, of the code `a_i` in the reflected binary Gray
///   code, the list whose entry number `b` is the output of `cc_binary_to_gray_spec` for `b`.
///   So it inverts `cc_binary_to_gray`.
module cc_gray_to_binary_spec #(
  parameter int unsigned Width = 1
) (
  input  logic [Width-1:0] a_i,
  output logic [Width-1:0] z_o
);

  // Binary search for `a_i` in the list, finding its position from the most significant bit
  // down. The position bits found above bit `k` select a block of the list. By the
  // construction of the list, the codes in the two halves of the block differ in bit `k`, so
  // bit `k` of the position selects the half whose codes have the bit `k` of `a_i`. The
  // block's first entry, whose position has every bit from `k` down cleared, is in its lower
  // half.
  for (genvar k = 0; k < Width; k++) begin : gen_search
    logic [Width-1:0] first, code;
    always_comb begin
      first = '0;
      for (int unsigned j = k + 1; j < Width; j++) begin
        first[j] = z_o[j];
      end
    end
    cc_binary_to_gray_spec #(.Width(Width)) i_lookup (.a_i(first), .z_o(code));
    assign z_o[k] = (code[k] != a_i[k]);
  end

endmodule : cc_gray_to_binary_spec
