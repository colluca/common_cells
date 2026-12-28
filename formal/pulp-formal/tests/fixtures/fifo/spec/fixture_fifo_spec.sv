// Copyright 2026 ETH Zurich and University of Bologna.
// Solderpad Hardware License, Version 0.51, see LICENSE for details.
// SPDX-License-Identifier: SHL-0.51

// Executable spec of fixture_fifo: a queue, whose head is `data_o`. `data_o` is unmasked
// only while the queue holds data. Domain: no push when full, no pop when empty.
module fixture_fifo_spec #(
  parameter int unsigned Depth     = 4,
  parameter int unsigned DataWidth = 8,
  localparam int unsigned UsageWidth = $clog2(Depth + 1)
) (
  input  logic                  clk_i,
  input  logic                  rst_ni,
  input  logic                  flush_i,
  input  logic                  push_i,
  input  logic [DataWidth-1:0]  data_i,
  input  logic                  pop_i,
  output logic                  full_o,
  output logic                  empty_o,
  output logic [UsageWidth-1:0] usage_o,
  output logic [DataWidth-1:0]  data_o,
  output logic [DataWidth-1:0]  data_o_care
);

  // The queue: `queue_q[0]` is its head, and it holds `count_q` entries.
  logic [Depth-1:0][DataWidth-1:0] queue_q, queue_d;
  logic [UsageWidth-1:0]           count_q, count_d;

  always_comb begin
    queue_d = queue_q;
    count_d = count_q;
    if (push_i) begin
      queue_d[count_d] = data_i;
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
    else if (flush_i) count_q <= '0;
    else count_q <= count_d;
  end

  assign full_o      = (count_q == UsageWidth'(Depth));
  assign empty_o     = (count_q == '0);
  assign usage_o     = count_q;
  assign data_o      = queue_q[0];
  assign data_o_care = {DataWidth{!empty_o}};

  always_comb begin
    no_push_when_full: assume (!(push_i && full_o));
    no_pop_when_empty: assume (!(pop_i && empty_o));
  end

endmodule
