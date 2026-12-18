// Copyright 2026 ETH Zurich and University of Bologna.
// Copyright and related rights are licensed under the Solderpad Hardware
// License, Version 0.51 (the "License"); you may not use this file except in
// compliance with the License. You may obtain a copy of the License at
// http://solderpad.org/licenses/SHL-0.51. Unless required by applicable law
// or agreed to in writing, software, hardware and materials distributed under
// this License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
// CONDITIONS OF ANY KIND, either express or implied. See the License for the
// specific language governing permissions and limitations under the License.

`include "common_cells/assertions.svh"

/// Canonical executable specification of `cc_rr_arb_tree`.
///
/// Arbitration among the `NumIn` inputs that request, by a priority index:
/// - The winner is the requesting input whose index is nearest to the priority in XOR
///   distance (`i ^ prio` smallest): it matches the priority in the most significant bits
///   possible. This is not a cyclic order: with priority 1, input 0 wins over input 2.
/// - `req_o` is high if any input requests. Then `idx_o` is the winner, `data_o` its data,
///   and `gnt_i` is forwarded to it alone on `gnt_o`.
/// - The priority is `rr_i` with `ExtPrio`. Otherwise it is an internal pointer, reset to 0,
///   which moves on every handshake (`req_o && gnt_i`): with `FairArb`, to the first
///   requesting input after it, cyclically, itself last; without, to the next index, modulo
///   `NumIn`. With `FairArb` and unchanging requests, the pointer is always the winner, so the
///   inputs are served in cyclic order.
/// - With `LockIn` (and the internal pointer), a request offered but not granted locks the
///   arbitration: in the next cycle, the requests of this cycle are arbitrated, not those on
///   `req_i`. Domain: while locked, an input does not withdraw its request.
/// - Nothing requesting, the outputs show a fixed index, `IdxNone`, which may be out of range:
///   then `data_o` is 0, else that input's data, and with `AxiVldRdy`, that input gets
///   `gnt_i`.
/// - With a single input, the arbiter passes it through, with neither pointer nor lock.
module cc_rr_arb_tree_spec #(
  parameter int unsigned  NumIn     = 64,
  parameter int unsigned  DataWidth = 32,
  parameter type          data_t    = logic [DataWidth-1:0],
  parameter bit           ExtPrio   = 1'b0,
  parameter bit           AxiVldRdy = 1'b0,
  parameter bit           LockIn    = 1'b0,
  parameter bit           FairArb   = 1'b1,
  localparam int unsigned IdxWidth  = (NumIn > 32'd1) ? unsigned'($clog2(NumIn)) : 32'd1,
  localparam type         idx_t     = logic [IdxWidth-1:0]
) (
  input  logic                clk_i,
  input  logic                rst_ni,
  input  logic                clr_i,
  input  idx_t                rr_i,
  input  logic    [NumIn-1:0] req_i,
  output logic    [NumIn-1:0] gnt_o,
  input  data_t   [NumIn-1:0] data_i,
  output logic                req_o,
  input  logic                gnt_i,
  output data_t               data_o,
  output idx_t                idx_o
);

  localparam bit Pointer = NumIn > 1 && !ExtPrio;
  localparam bit Lock    = Pointer && LockIn;
  // The index shown when nothing requests.
  localparam int unsigned IdxNone = (NumIn <= 1)              ? 0 :
                                    (NumIn == 2**IdxWidth) ? NumIn - 1 : 2**IdxWidth - 2;

  logic [NumIn-1:0] req, req_q;  // the requests arbitrated, and those of the last cycle
  logic             lock_q;      // a request was offered but not granted in the last cycle
  idx_t             ptr_q, ptr_d, prio, win, next;
  logic             handshake;

  assign req       = (Lock && lock_q) ? req_q : req_i;
  assign prio      = Pointer ? ptr_q : rr_i;
  assign req_o     = |req;
  assign handshake = req_o && gnt_i;

  // The winner: the requesting input nearest to the priority in XOR distance.
  always_comb begin
    automatic logic found = 1'b0;
    win = '0;
    for (int unsigned i = 0; i < NumIn; i++) begin
      if (req[i] && (!found || (idx_t'(i) ^ prio) < (win ^ prio))) begin
        win   = idx_t'(i);
        found = 1'b1;
      end
    end
  end

  always_comb begin
    gnt_o = '0;
    if (req_o) begin
      idx_o      = win;
      data_o     = data_i[win];
      gnt_o[win] = gnt_i;
    end else begin
      idx_o  = idx_t'(IdxNone);
      data_o = (IdxNone < NumIn) ? data_i[IdxNone] : '0;
      if (AxiVldRdy && IdxNone < NumIn) gnt_o[IdxNone] = gnt_i;
    end
  end

  // The next pointer: with FairArb, the first requesting input after the pointer,
  // cyclically, the pointer itself last; without, the next index, modulo NumIn.
  always_comb begin
    automatic logic found = 1'b0;
    next = '0;
    if (FairArb) begin
      for (int unsigned k = 1; k <= NumIn; k++) begin
        automatic int unsigned i = (int'(ptr_q) + k) % NumIn;
        if (!found && req[i]) begin
          next  = idx_t'(i);
          found = 1'b1;
        end
      end
    end else begin
      next = (ptr_q == idx_t'(NumIn-1)) ? '0 : ptr_q + 1'b1;
    end
  end
  assign ptr_d = handshake ? next : ptr_q;

  if (Pointer) begin : gen_pointer
    always_ff @(posedge clk_i or negedge rst_ni) begin
      if (!rst_ni)    ptr_q <= '0;
      else if (clr_i) ptr_q <= '0;
      else            ptr_q <= ptr_d;
    end
  end else begin : gen_no_pointer
    assign ptr_q = '0;
  end

  if (Lock) begin : gen_lock
    always_ff @(posedge clk_i or negedge rst_ni) begin
      if (!rst_ni) begin
        lock_q <= 1'b0;
        req_q  <= '0;
      end else if (clr_i) begin
        lock_q <= 1'b0;
        req_q  <= '0;
      end else begin
        lock_q <= req_o && !gnt_i;
        req_q  <= req;
      end
    end

    `ASSUME(lock_req, req_o && !gnt_i |=> (req_q & req_i) == req_q, clk_i, !rst_ni || clr_i,
            "While locked, an input does not withdraw its request.")
  end else begin : gen_no_lock
    assign lock_q = 1'b0;
    assign req_q  = '0;
  end

endmodule
