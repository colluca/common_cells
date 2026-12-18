// Copyright 2020 ETH Zurich and University of Bologna.
// Copyright and related rights are licensed under the Solderpad Hardware
// License, Version 0.51 (the "License"); you may not use this file except in
// compliance with the License. You may obtain a copy of the License at
// http://solderpad.org/licenses/SHL-0.51. Unless required by applicable law
// or agreed to in writing, software, hardware and materials distributed under
// this License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
// CONDITIONS OF ANY KIND, either express or implied. See the License for the
// specific language governing permissions and limitations under the License.

// Authors:
// - Andreas Kurth <akurth@iis.ee.ethz.ch>

`include "common_cells/assertions.svh"
`include "common_cells/registers.svh"

/// Dynamic stream fork: Connects the input stream (ready-valid) handshake to a combination of output
/// stream handshake.  The combination is determined dynamically through another stream, which
/// provides a bitmask for the fork.  For each input stream handshake, every output stream handshakes
/// exactly once. The input stream only handshakes when all output streams have handshaked, but the
/// output streams do not have to handshake simultaneously.
///
/// This module has no data ports because stream data does not need to be forked: the data of the
/// input stream can just be applied at all output streams.
module cc_stream_fork_dynamic #(
  /// Number of output streams
  parameter int unsigned NumOup = 32'd1 // Synopsys DC requires a default value for parameters.
) (
  /// Clock
  input  logic              clk_i,
  /// Asynchronous reset active low
  input  logic              rst_ni,
  /// Synchronous clear active high
  input  logic              clr_i,
  /// Input stream valid handshake,
  input  logic              valid_i,
  /// Input stream ready handshake
  output logic              ready_o,
  /// Selection mask for the output handshake
  input  logic [NumOup-1:0] sel_i,
  /// Selection mask valid
  input  logic              sel_valid_i,
  /// Selection mask ready
  output logic              sel_ready_o,
  /// Output streams valid handshakes
  output logic [NumOup-1:0] valid_o,
  /// Output streams ready handshakes
  input  logic [NumOup-1:0] ready_i
);

  // The outputs that have taken the current item.
  logic [NumOup-1:0] taken_d, taken_q;
  logic              offered;

  // An item is offered while the input stream and the selection stream are both valid.
  assign offered = valid_i & sel_valid_i;

  // A selected output is valid until it has taken the item.
  assign valid_o = {NumOup{offered}} & sel_i & ~taken_q;

  // The input and the selection complete together, once every output has taken the item or takes
  // it in this cycle.
  assign ready_o     = offered & (&(taken_q | ~sel_i | ready_i));
  assign sel_ready_o = ready_o;

  // An output that is not selected takes the item at once, without a handshake.
  assign taken_d = ready_o ? '0 : taken_q | ({NumOup{offered}} & (~sel_i | ready_i));

  `FFARNC(taken_q, taken_d, clr_i, '0, clk_i, rst_ni)

`ifndef COMMON_CELLS_ASSERTS_OFF
  `ASSERT_INIT(n_oup_0, NumOup >= 1, "NumOup must be at least 1!")

  `ASSUME_STABLE(ValidStable, offered, ready_o, offered)
  `ASSUME_STABLE(SelStable, offered, ready_o, sel_i)
`endif
endmodule
