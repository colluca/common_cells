// Copyright 2026 ETH Zurich and University of Bologna.
// Copyright and related rights are licensed under the Solderpad Hardware
// License, Version 0.51 (the "License"); you may not use this file except in
// compliance with the License. You may obtain a copy of the License at
// http://solderpad.org/licenses/SHL-0.51. Unless required by applicable law
// or agreed to in writing, software, hardware and materials distributed under
// this License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
// CONDITIONS OF ANY KIND, either express or implied. See the License for the
// specific language governing permissions and limitations under the License.

/// Canonical executable specification of `cc_fifo`.
///
/// A first-in first-out queue of up to `Depth` entries:
/// - `rst_ni` low (asynchronous), `clr_i` or `flush_i`: the queue is emptied. The two
///   differ only in data that is not cared.
/// - Otherwise `push_i` appends `data_i` to the queue, and `pop_i` removes its head.
/// - `usage_o` is the number of entries, and `full_o` is set if there are `Depth`.
/// - `data_o` is the head of the queue, and `empty_o` is set if there is none. With
///   `FallThrough`, a push to an empty queue is the head already: it is on `data_o` in the
///   same cycle, and a pop in that cycle removes it.
/// - `data_o` is cared only if `empty_o` is not set.
///
/// Domain: no push when full, and no pop when `empty_o` is set.
module cc_fifo_spec #(
  parameter bit          FallThrough = 1'b0,
  parameter int unsigned DataWidth   = 32,
  parameter int unsigned Depth       = 8,
  parameter type         data_t      = logic [DataWidth-1:0],
  localparam int unsigned UsageWidth = cc_pkg::cnt_width(Depth)
) (
  input  logic                    clk_i,
  input  logic                    rst_ni,
  input  logic                    clr_i,
  input  logic                    flush_i,
  output logic                    full_o,
  output logic                    empty_o,
  output logic [UsageWidth-1:0]   usage_o,
  input  data_t                   data_i,
  input  logic                    push_i,
  output data_t                   data_o,
  output logic [$bits(data_t)-1:0] data_o_care,
  input  logic                    pop_i
);

  // The queue: `queue_q[0]` is its head, and it holds `count_q` entries.
  data_t [Depth-1:0]     queue_q, queue_d;
  logic [UsageWidth-1:0] count_q, count_d;

  always_comb begin
    queue_d = queue_q;
    count_d = count_q;
    if (push_i) begin
      queue_d[count_q] = data_i;
      count_d          = count_d + 1'b1;
    end
    if (pop_i) begin
      for (int unsigned i = 0; i + 1 < Depth; i++) queue_d[i] = queue_d[i+1];
      count_d = count_d - 1'b1;
    end
  end

  always_ff @(posedge clk_i) queue_q <= queue_d;

  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) count_q <= '0;
    else if (clr_i || flush_i) count_q <= '0;
    else count_q <= count_d;
  end

  assign usage_o     = count_q;
  assign full_o      = (count_q == UsageWidth'(Depth));
  assign empty_o     = (count_q == '0) && !(FallThrough && push_i);
  assign data_o      = (FallThrough && count_q == '0) ? data_i : queue_q[0];
  assign data_o_care = {$bits(data_t){!empty_o}};

  always_comb begin
    no_push_when_full: assume (!(push_i && full_o));
    no_pop_when_empty: assume (!(pop_i && empty_o));
  end

endmodule
