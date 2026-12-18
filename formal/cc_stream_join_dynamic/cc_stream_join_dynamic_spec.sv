// Copyright 2026 ETH Zurich and University of Bologna.
// Copyright and related rights are licensed under the Solderpad Hardware
// License, Version 0.51 (the "License"); you may not use this file except in
// compliance with the License. You may obtain a copy of the License at
// http://solderpad.org/licenses/SHL-0.51. Unless required by applicable law
// or agreed to in writing, software, hardware and materials distributed under
// this License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
// CONDITIONS OF ANY KIND, either express or implied. See the License for the
// specific language governing permissions and limitations under the License.

module cc_stream_join_dynamic_spec #(
  parameter int unsigned NumInp = 32'd1
) (
  input  logic [NumInp-1:0] inp_valid_i,
  output logic [NumInp-1:0] inp_ready_o,
  input  logic [NumInp-1:0] sel_i,
  output logic              oup_valid_o,
  input  logic              oup_ready_i
);

  // The output is valid when at least one input is selected, and every selected input is
  // valid.
  assign oup_valid_o = (sel_i != '0) && ((inp_valid_i & sel_i) == sel_i);

  // The handshake of the output completes the handshakes of the selected inputs.
  assign inp_ready_o = (oup_valid_o && oup_ready_i) ? sel_i : '0;

endmodule : cc_stream_join_dynamic_spec
