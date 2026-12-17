// Copyright 2026 ETH Zurich and University of Bologna.
// Copyright and related rights are licensed under the Solderpad Hardware
// License, Version 0.51 (the "License"); you may not use this file except in
// compliance with the License. You may obtain a copy of the License at
// http://solderpad.org/licenses/SHL-0.51. Unless required by applicable law
// or agreed to in writing, software, hardware and materials distributed under
// this License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
// CONDITIONS OF ANY KIND, either express or implied. See the License for the
// specific language governing permissions and limitations under the License.

/// Canonical executable specification of `cc_delta_counter`.
///
/// This model is the single source of truth for the behaviour of `cc_delta_counter`. It is
/// checked against the RTL by pulp-formal (`formal/pulp-formal`) for the configurations
/// listed in `scope.yaml`. It has the same ports as `cc_delta_counter`; every output is
/// compared in every cycle, from the reset in cycle 0 on.
///
/// Behaviour, in order of priority:
/// - `rst_ni` low (asynchronous): the count is `RstVal`, and no overflow is flagged.
/// - `clr_i`: the count becomes `RstVal`, and the overflow flag is cleared.
/// - `load_i`: the count becomes `d_i`, and the overflow flag is cleared.
/// - `en_i`: the count goes up, or down if `down_i`, by `delta_i`.
/// - Otherwise the count holds.
///
/// `q_o` is the count modulo 2**Width. `overflow_o`:
/// - `StickyOverflow == 0`: bit `Width` of the count kept modulo 2**(Width+1). It toggles
///   each time `q_o` wraps around, and is cleared by a reset, clear or load, as `RstVal` and
///   `d_i` have `Width` bits.
/// - `StickyOverflow == 1`: set once an enabled step has made `q_o` wrap around, up past its
///   maximum or down past 0, since the last reset, clear or load.
module cc_delta_counter_spec #(
  parameter int unsigned      Width          = 4,
  parameter bit               StickyOverflow = 1'b0,
  parameter logic [Width-1:0] RstVal         = '0
) (
  input  logic             clk_i,
  input  logic             rst_ni,
  input  logic             clr_i,
  input  logic             en_i,
  input  logic             load_i,
  input  logic             down_i,
  input  logic [Width-1:0] delta_i,
  input  logic [Width-1:0] d_i,
  output logic [Width-1:0] q_o,
  output logic             overflow_o
);

  localparam logic [Width:0] Max = {1'b0, {Width{1'b1}}};

  // The count, modulo 2**(Width+1).
  logic [Width:0] count;
  // `q_o` wrapped around since the last reset, clear or load.
  logic           wrapped;
  // An enabled step from the current count makes `q_o` wrap around.
  logic           step_wraps;

  assign step_wraps = down_i ? delta_i > count[Width-1:0]
                             : {1'b0, count[Width-1:0]} + delta_i > Max;

  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      count   <= {1'b0, RstVal};
      wrapped <= 1'b0;
    end else if (clr_i) begin
      count   <= {1'b0, RstVal};
      wrapped <= 1'b0;
    end else if (load_i) begin
      count   <= {1'b0, d_i};
      wrapped <= 1'b0;
    end else if (en_i) begin
      count   <= down_i ? count - delta_i : count + delta_i;
      wrapped <= wrapped || step_wraps;
    end
  end

  assign q_o        = count[Width-1:0];
  assign overflow_o = StickyOverflow ? wrapped : count[Width];

endmodule
