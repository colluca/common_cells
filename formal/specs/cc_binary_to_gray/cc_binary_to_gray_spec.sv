// Copyright 2026 ETH Zurich and University of Bologna.
// Copyright and related rights are licensed under the Solderpad Hardware
// License, Version 0.51 (the "License"); you may not use this file except in
// compliance with the License. You may obtain a copy of the License at
// http://solderpad.org/licenses/SHL-0.51. Unless required by applicable law
// or agreed to in writing, software, hardware and materials distributed under
// this License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
// CONDITIONS OF ANY KIND, either express or implied. See the License for the
// specific language governing permissions and limitations under the License.

/// Canonical executable specification of `cc_binary_to_gray`.
///
/// Behaviour:
/// - `z_o` is entry number `a_i`, counting from 0, of the reflected binary Gray code: the list
///   of all `Width`-bit codes, built by reflection. The list of 1-bit codes is 0, 1. The list
///   of `k+1`-bit codes is the list of `k`-bit codes with a 0 prepended to each, followed by
///   the same list in reverse order with a 1 prepended to each.
module cc_binary_to_gray_spec #(
  parameter int unsigned Width = 1
) (
  input  logic [Width-1:0] a_i,
  output logic [Width-1:0] z_o
);

  // Legal configurations: at least one bit, and `Width` fits a positive `int`. SV tools read
  // range bounds as signed 32-bit values, so beyond that `[Width-1:0]` is not `Width` bits wide,
  // and the loop below, which counts with an `int`, does not run.
  initial begin
    legal_width: assume (Width > 0 && Width <= 32'h7FFF_FFFF);
  end

  // Walk down the construction from the most significant bit. At bit `k` the entry is in the
  // list of `k+1`-bit codes, at position `a[k:0]`. In the first half, the entry starts with
  // 0 and continues as entry `a[k-1:0]` of the `k`-bit list. In the second half, it starts
  // with 1 and continues as entry `a[k-1:0]` of the reversed `k`-bit list, which is entry
  // `2^k - 1 - a[k-1:0]` of the `k`-bit list. The position in the reversed `k`-bit list can
  // also be calculated as `~a[k-1:0]`, which is equal to `2^k - 1 - a[k-1:0]`.
  // Instead of repeatedly inverting `a_i`, we just keep track of how many times it has been
  // inverted, or rather if it has been inverted an odd or even number of times, in which case
  // it is inverted or not. A single bit `mirrored` is used to keep track of this.
  always_comb begin
    logic mirrored;
    mirrored = 1'b0;
    for (int k = int'(Width) - 1; k >= 0; k--) begin
      logic pos_k;
      pos_k  = mirrored ? ~a_i[k] : a_i[k];  // bit k of the position
      z_o[k] = pos_k;                        // first half: starts with 0, second half: with 1
      if (pos_k) mirrored = !mirrored;       // second half: mirror the position
    end
  end

endmodule : cc_binary_to_gray_spec
