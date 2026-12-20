// Copyright 2020 ETH Zurich and University of Bologna.
// Solderpad Hardware License, Version 0.51, see LICENSE for details.
// SPDX-License-Identifier: SHL-0.51

// Author: Fabian Schuiki <fschuiki@iis.ee.ethz.ch>
// Author: Paul Scheffler <paulsc@iis.ee.ethz.ch>

`include "common_cells/assertions.svh"

module cc_credit_counter #(
  parameter int unsigned NumCredits      = 0,
  /// Whether credit is full or empty on reset
  parameter bit          InitCreditEmpty = 1'b0,
  /// Derived parameters *Do not override*
  localparam int unsigned InitNumCredits  = InitCreditEmpty ? '0 : NumCredits,
  localparam type         credit_cnt_t    = logic [$clog2(NumCredits):0]
) (
  input  logic clk_i,  // Clock
  input  logic rst_ni, // Asynchronous reset active low
  input  logic clr_i,  // Synchronous clear active high; reinitializes credit, takes priority

  output credit_cnt_t credit_o,

  input  logic credit_give_i,
  input  logic credit_take_i,

  output logic credit_left_o,
  output logic credit_crit_o,  // Giving one more credit will fill the credits
  output logic credit_full_o
);

  credit_cnt_t credit_q;
  logic increment, decrement;

  assign decrement = credit_take_i & ~credit_give_i;
  assign increment = ~credit_take_i & credit_give_i;

  cc_counter #(
    .Width  ($bits(credit_cnt_t)),
    .RstVal (credit_cnt_t'(InitNumCredits))
  ) i_counter (
    .clk_i,
    .rst_ni,
    .clr_i,
    .en_i       (increment | decrement),
    .load_i     (1'b0),
    .down_i     (decrement),
    .d_i        ('0),
    .q_o        (credit_q),
    .overflow_o ()
  );

  assign credit_o       = credit_q;
  assign credit_left_o  = (credit_q != '0);
  assign credit_crit_o  = (credit_q == NumCredits-1);
  assign credit_full_o  = (credit_q == NumCredits);

  // Requirements on the inputs: no credit is taken when none is left, and none is given when all
  // are there.
  `ifndef COMMON_CELLS_ASSERTS_OFF
  `ASSUME(CreditUnderflow, !(credit_o == '0 && decrement))
  `ASSUME(CreditOverflow, !(credit_o == NumCredits && increment))
  `endif

endmodule
