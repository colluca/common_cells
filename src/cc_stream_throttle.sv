// Copyright 2022 ETH Zurich and University of Bologna.
// Solderpad Hardware License, Version 0.51, see LICENSE for details.
// SPDX-License-Identifier: SHL-0.51
//
// Thomas Benz <tbenz@ethz.ch>

`include "common_cells/assertions.svh"

/// Throttles a ready valid handshaked bus. The maximum number of outstanding transfers have to
/// be set as a compile-time parameter, whereas the number of outstanding transfers can be set
/// during runtime. This module assumes either in-order processing of the requests or
/// indistinguishability of the request/responses.
module cc_stream_throttle #(
    /// The maximum amount of allowable outstanding requests
    parameter int unsigned MaxNumPending = 1,
    /// The width of the credit counter (*DO NOT OVERWRITE*)
    localparam int unsigned CntWidth = cc_pkg::idx_width(MaxNumPending),
    /// The type of the credit counter (*DO NOT OVERWRITE*)
    localparam type credit_t = logic [CntWidth-1:0]
) (
    /// Clock
    input  logic clk_i,
    /// Asynchronous reset active low
    input  logic rst_ni,
    /// Synchronous clear active high
    input  logic clr_i,

    /// Request valid in
    input  logic    req_valid_i,
    /// Request valid out
    output logic    req_valid_o,
    /// Request ready in
    input  logic    req_ready_i,
    /// Request ready out
    output logic    req_ready_o,

    /// Response valid in
    input  logic    rsp_valid_i,
    /// Response ready in
    input  logic    rsp_ready_i,

    /// Amount of credit (number of outstanding transfers); 0 blocks all requests
    input  credit_t credit_i
);

    // The number of pending transfers: requests passed on, minus responses received. Valid is
    // passed through while it is below the credit.
    credit_t credit_q;

    logic req_handshake, rsp_handshake;

    // we have credit available
    logic credit_available;

    assign req_handshake = req_valid_o & req_ready_o;
    assign rsp_handshake = rsp_valid_i & rsp_ready_i;

    // Count up on a request and down on a response, which assumes in-order responses. A request
    // and a response in the same cycle cancel out.
    cc_counter #(
        .Width (CntWidth)
    ) i_credit_counter (
        .clk_i,
        .rst_ni,
        .clr_i,
        .en_i       (req_handshake ^ rsp_handshake),
        .load_i     (1'b0),
        .down_i     (rsp_handshake),
        .d_i        ('0),
        .q_o        (credit_q),
        .overflow_o ()
    );

    // credit is available while fewer transfers are pending than the credit allows, so a credit of
    // 0 blocks all requests
    assign credit_available = credit_q < credit_i;

    // a request is passed on as valid if the input is valid and we have credit.
    assign req_valid_o = req_valid_i & credit_available;

    // a request is passed on as ready if the input is ready and we have credit.
    assign req_ready_o = req_ready_i & credit_available;

    // A requirement on the inputs: every response answers a previous request, or one accepted in
    // the same cycle.
    `ifndef COMMON_CELLS_ASSERTS_OFF
    `ASSUME(RspAnswersReq, !rsp_handshake || credit_q != '0 || req_handshake)
    `endif

endmodule : cc_stream_throttle
