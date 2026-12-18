// Copyright 2026 ETH Zurich and University of Bologna.
// Solderpad Hardware License, Version 0.51, see LICENSE for details.
// SPDX-License-Identifier: SHL-0.51

// A FIFO on a circular buffer, with a flush. Its memory is never reset, so `data_o` is
// arbitrary while it is empty.
module fixture_fifo #(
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
  output logic [DataWidth-1:0]  data_o
);

  localparam int unsigned PtrWidth = (Depth > 1) ? $clog2(Depth) : 1;

  logic [Depth-1:0][DataWidth-1:0] mem_q;
  logic [PtrWidth-1:0]             rd_q, wr_q;
  logic [UsageWidth-1:0]           cnt_q;
  logic                            push, pop;

  assign push = push_i;
  assign pop  = pop_i;

  function automatic logic [PtrWidth-1:0] next(logic [PtrWidth-1:0] ptr);
    return (ptr == PtrWidth'(Depth - 1)) ? '0 : ptr + 1'b1;
  endfunction

  always_ff @(posedge clk_i) begin
    if (push) mem_q[wr_q] <= data_i;
  end

  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      rd_q  <= '0;
      wr_q  <= '0;
      cnt_q <= '0;
    end else if (flush_i) begin
      rd_q  <= '0;
      wr_q  <= '0;
      cnt_q <= '0;
    end else begin
      if (push) wr_q <= next(wr_q);
      if (pop) rd_q <= next(rd_q);
      cnt_q <= cnt_q + push - pop;
    end
  end

  assign full_o  = (cnt_q == UsageWidth'(Depth));
  assign empty_o = (cnt_q == '0);
  assign usage_o = cnt_q;
  assign data_o  = mem_q[rd_q];

  no_push_when_full: assume property (@(posedge clk_i) disable iff (!rst_ni)
                                      full_o |-> !push_i);
  no_pop_when_empty: assume property (@(posedge clk_i) disable iff (!rst_ni)
                                      empty_o |-> !pop_i);

endmodule
