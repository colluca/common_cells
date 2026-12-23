// Copyright 2026 ETH Zurich and University of Bologna.
// Copyright and related rights are licensed under the Solderpad Hardware
// License, Version 0.51 (the "License"); you may not use this file except in
// compliance with the License. You may obtain a copy of the License at
// http://solderpad.org/licenses/SHL-0.51. Unless required by applicable law
// or agreed to in writing, software, hardware and materials distributed under
// this License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
// CONDITIONS OF ANY KIND, either express or implied. See the License for the
// specific language governing permissions and limitations under the License.

module cc_heaviside_spec #(
  parameter  int unsigned Width    = 32,
  localparam int unsigned IdxWidth = cc_pkg::idx_width(Width)
) (
  input  logic [IdxWidth-1:0] x_i,
  output logic [Width-1:0]    mask_o
);

  always_comb begin
    for (int unsigned i = 0; i < Width; i++) begin
      mask_o[i] = (i <= unsigned'(x_i));
    end
  end

endmodule : cc_heaviside_spec
