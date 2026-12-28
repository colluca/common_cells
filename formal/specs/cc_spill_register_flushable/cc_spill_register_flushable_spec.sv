// Copyright 2026 ETH Zurich and University of Bologna.
// Copyright and related rights are licensed under the Solderpad Hardware
// License, Version 0.51 (the "License"); you may not use this file except in
// compliance with the License. You may obtain a copy of the License at
// http://solderpad.org/licenses/SHL-0.51. Unless required by applicable law
// or agreed to in writing, software, hardware and materials distributed under
// this License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
// CONDITIONS OF ANY KIND, either express or implied. See the License for the
// specific language governing permissions and limitations under the License.

/// Canonical executable specification of `cc_spill_register_flushable`.
///
/// With `Bypass`, a wire: the output handshake and data are those of the input.
///
/// Otherwise a two-entry queue (`cc_fifo_spec`, without fall-through) between two streams,
/// as `cc_stream_fifo` connects it: a handshake on the input (`valid_i` and `ready_o`)
/// pushes `data_i`, and one on the output (`valid_o` and `ready_i`) pops the head.
/// `ready_o` is set if the queue is not full, and `valid_o` if it is not empty.
///
/// `data_o` is unmasked only if `valid_o` is set.
///
/// Domain: no flush together with a valid input, unless `Bypass` is set.
module cc_spill_register_flushable_spec #(
  parameter type data_t = logic,
  parameter bit  Bypass = 1'b0
) (
  input  logic                     clk_i,
  input  logic                     rst_ni,
  input  logic                     clr_i,
  input  logic                     valid_i,
  input  logic                     flush_i,
  output logic                     ready_o,
  input  data_t                    data_i,
  output logic                     valid_o,
  input  logic                     ready_i,
  output data_t                    data_o,
  output logic [$bits(data_t)-1:0] data_o_care
);

  if (Bypass) begin : gen_bypass
    assign ready_o     = ready_i;
    assign valid_o     = valid_i;
    assign data_o      = data_i;
    assign data_o_care = {$bits(data_t){valid_i}};
  end else begin : gen_queue
    logic full, empty;

    cc_fifo_spec #(
      .FallThrough(1'b0),
      .Depth      (2),
      .data_t     (data_t)
    ) i_queue (
      .clk_i,
      .rst_ni,
      .clr_i,
      .flush_i,
      .full_o     (full),
      .empty_o    (empty),
      .usage_o    (),
      .data_i,
      .push_i     (valid_i && !full),
      .data_o,
      .data_o_care,
      .pop_i      (ready_i && !empty)
    );

    assign ready_o = !full;
    assign valid_o = !empty;

    always_comb no_flush_with_valid: assume (!(flush_i && valid_i));
  end

endmodule
