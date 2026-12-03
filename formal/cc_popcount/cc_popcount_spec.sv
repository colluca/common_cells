// Copyright 2026 ETH Zurich and University of Bologna.
// Copyright and related rights are licensed under the Solderpad Hardware
// License, Version 0.51 (the "License"); you may not use this file except in
// compliance with the License. You may obtain a copy of the License at
// http://solderpad.org/licenses/SHL-0.51. Unless required by applicable law
// or agreed to in writing, software, hardware and materials distributed under
// this License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
// CONDITIONS OF ANY KIND, either express or implied. See the License for the
// specific language governing permissions and limitations under the License.

/// Canonical executable specification of `cc_popcount`.
///
/// This model is the single source of truth for the behaviour of `cc_popcount`. It is checked
/// against the RTL by pulp-formal (`formal/pulp-formal`) for the configurations listed in
/// `scope.yaml`.
/// It has the same ports as `cc_popcount`; every output is compared on every input, so it must
/// define every output bit for every input.
///
/// Behaviour:
/// - `popcount_o` is the number of set bits in `data_i`, as computed by the SystemVerilog
///   function `$countones()`. `PopcountWidth` bits always hold it, so the cast to that width
///   never truncates.
module cc_popcount_spec #(
  parameter  int unsigned InputWidth    = 256,
  localparam int unsigned PopcountWidth = $clog2(InputWidth+1)
) (
  input  logic [InputWidth-1:0]    data_i,
  output logic [PopcountWidth-1:0] popcount_o
);

  assign popcount_o = PopcountWidth'($countones(data_i));

endmodule : cc_popcount_spec
