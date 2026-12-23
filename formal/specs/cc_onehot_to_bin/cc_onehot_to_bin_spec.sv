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

/// Canonical executable specification of `cc_onehot_to_bin`: `bin_o` is the index of the bit
/// set in `onehot_i`, or 0 if none is.
module cc_onehot_to_bin_spec #(
  parameter  int unsigned OnehotWidth = 16,
  localparam int unsigned BinWidth    = OnehotWidth == 1 ? 1 : $clog2(OnehotWidth)
) (
  input  logic [OnehotWidth-1:0] onehot_i,
  output logic [BinWidth-1:0]    bin_o
);

  always_comb begin
    `ASSUME_I(at_most_one_bit_set, $onehot0(onehot_i))
  end

  always_comb begin
    bin_o = '0;
    for (int unsigned i = 0; i < OnehotWidth; i++) begin
      if (onehot_i[i]) bin_o = BinWidth'(i);
    end
  end

endmodule : cc_onehot_to_bin_spec
