// Copyright 2026 ETH Zurich and University of Bologna.
// Copyright and related rights are licensed under the Solderpad Hardware
// License, Version 0.51 (the "License"); you may not use this file except in
// compliance with the License. You may obtain a copy of the License at
// http://solderpad.org/licenses/SHL-0.51. Unless required by applicable law
// or agreed to in writing, software, hardware and materials distributed under
// this License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
// CONDITIONS OF ANY KIND, either express or implied. See the License for the
// specific language governing permissions and limitations under the License.

/// Canonical executable specification of `cc_plru_tree`.
///
/// Tree pseudo least recently used (PLRU) replacement over `Entries` entries, a power of
/// two. The entries are the leaves of a complete binary tree, and each inner node points to
/// one half of its subtree, the one used less recently:
/// - `rst_ni` low (asynchronous), or `clr_i`: every node points to its lower half, so entry
///   0 is the PLRU entry.
/// - Entry `i` used (`used_i[i]`): every node on the path from the root to entry `i` points
///   to the other half, away from entry `i`.
/// - `plru_o` is one-hot: it selects the PLRU entry, the one reached from the root by
///   following the pointers.
///
/// Domain: at most one entry is used per cycle.
module cc_plru_tree_spec #(
  parameter int unsigned Entries = 16
) (
  input  logic               clk_i,
  input  logic               rst_ni,
  input  logic               clr_i,
  input  logic [Entries-1:0] used_i,
  output logic [Entries-1:0] plru_o
);

  localparam int unsigned LogEntries = $clog2(Entries);

  // The nodes are numbered as in a binary heap: the root is node 1, and the children of node
  // `n` are node `2n`, its lower half, and node `2n+1`, its upper half. Inner nodes are 1 to
  // `Entries-1`, and the leaf of entry `i` is node `Entries+i`, so each step down from the root
  // appends one bit of the entry's index, most significant first.
  // `upper_q[n]`: inner node `n` points to its upper half. Bit 0 is unused.
  logic [Entries-1:0] upper_q, upper_d;

  // The index of the used entry.
  logic [LogEntries-1:0] used_idx;
  cc_onehot_to_bin_spec #(.OnehotWidth(Entries)) i_used_idx (.onehot_i(used_i), .bin_o(used_idx));

  always_comb begin
    automatic int unsigned node;
    automatic logic        half;
    // Walk down to the used entry, and point each node on the way to the other half.
    upper_d = upper_q;
    if (|used_i) begin
      node = 1;
      for (int unsigned d = 0; d < LogEntries; d++) begin
        half          = used_idx[LogEntries-1-d];
        upper_d[node] = !half;
        node          = 2 * node + half;
      end
    end
  end

  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni)    upper_q <= '0;
    else if (clr_i) upper_q <= '0;
    else            upper_q <= upper_d;
  end

  // Walk down from the root, following the pointers, to the PLRU entry.
  always_comb begin
    automatic int unsigned node;
    node = 1;
    for (int unsigned d = 0; d < LogEntries; d++) begin
      node = 2 * node + upper_q[node];
    end
    plru_o                 = '0;
    plru_o[node - Entries] = 1'b1;
  end

endmodule
