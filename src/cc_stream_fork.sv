// Copyright 2018 ETH Zurich and University of Bologna.
// Copyright and related rights are licensed under the Solderpad Hardware
// License, Version 0.51 (the "License"); you may not use this file except in
// compliance with the License. You may obtain a copy of the License at
// http://solderpad.org/licenses/SHL-0.51. Unless required by applicable law
// or agreed to in writing, software, hardware and materials distributed under
// this License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
// CONDITIONS OF ANY KIND, either express or implied. See the License for the
// specific language governing permissions and limitations under the License.

// Stream fork: Connects the input stream (ready-valid) handshake to *all* of `NumOup` output stream
// handshakes. For each input stream handshake, every output stream handshakes exactly once. The
// input stream only handshakes when all output streams have handshaked, but the output streams do
// not have to handshake simultaneously.
//
// It is `cc_stream_fork_dynamic` with every output selected.
//
// This module has no data ports because stream data does not need to be forked: the data of the
// input stream can just be applied at all output streams.

`include "common_cells/assertions.svh"

module cc_stream_fork #(
    parameter int unsigned NumOup = 1  // Synopsys DC requires a default value for parameters.
) (
    input  logic              clk_i,   // Clock
    input  logic              rst_ni,  // Asynchronous reset active low
    input  logic              clr_i,   // Synchronous clear active high
    input  logic              valid_i,
    output logic              ready_o,
    output logic [NumOup-1:0] valid_o,
    input  logic [NumOup-1:0] ready_i
);

    cc_stream_fork_dynamic #(
        .NumOup (NumOup)
    ) i_fork (
        .clk_i,
        .rst_ni,
        .clr_i,
        .valid_i,
        .ready_o,
        .sel_i       ('1),
        .sel_valid_i (1'b1),
        .sel_ready_o (),
        .valid_o,
        .ready_i
    );

`ifndef COMMON_CELLS_ASSERTS_OFF
    `ASSERT_INIT(n_oup_0, NumOup >= 1, "Number of outputs must be at least 1!")
`endif

endmodule
