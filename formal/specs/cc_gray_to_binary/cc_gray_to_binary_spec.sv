// Copyright 2026 ETH Zurich and University of Bologna.
// Copyright and related rights are licensed under the Solderpad Hardware
// License, Version 0.51 (the "License"); you may not use this file except in
// compliance with the License. You may obtain a copy of the License at
// http://solderpad.org/licenses/SHL-0.51. Unless required by applicable law
// or agreed to in writing, software, hardware and materials distributed under
// this License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
// CONDITIONS OF ANY KIND, either express or implied. See the License for the
// specific language governing permissions and limitations under the License.

`include "common_cells/assertions.svh"

/// Canonical predicate specification of `cc_gray_to_binary`: `z_o` is the binary number whose
/// Gray code is `a_i`.
module cc_gray_to_binary_spec #(
  parameter int unsigned Width = 1
) (
  input  logic [Width-1:0] a_i,
  input  logic [Width-1:0] z_o
);

  logic [Width-1:0] gray;

  cc_binary_to_gray_spec #(.Width(Width)) i_gray (.a_i(z_o), .z_o(gray));

  always_comb begin
    `ASSERT_I(inverse, gray == a_i)
  end

endmodule : cc_gray_to_binary_spec
