// Copyright 2026 ETH Zurich and University of Bologna.
// Copyright and related rights are licensed under the Solderpad Hardware
// License, Version 0.51 (the "License"); you may not use this file except in
// compliance with the License. You may obtain a copy of the License at
// http://solderpad.org/licenses/SHL-0.51. Unless required by applicable law
// or agreed to in writing, software, hardware and materials distributed under
// this License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
// CONDITIONS OF ANY KIND, either express or implied. See the License for the
// specific language governing permissions and limitations under the License.

/// Canonical executable specification of `cc_ecc_encode`.
///
/// `data_o` is the code word of `data_i` in the extended Hamming code (SECDED): a Hamming
/// code word of `CwWidth` bits, and above it a leading parity bit. The example below is for
/// `DataWidth` 4, which needs 3 parity bits, so `CwWidth` is 7; `d` stands for `data_i`.
///
/// The bits of the Hamming code word are numbered from 1, not 0: bit `p - 1` of `data_o` is
/// at position `p`. The leading parity bit has no position. The positions that are powers of
/// two hold the parity bits, here p1, p2 and p4; the others hold the bits of `data_i`, in
/// order:
///
///   bit of data_o:  7        6     5     4     3     2     1     0
///   position:       -        7     6     5     4     3     2     1
///   content:        leading  d[3]  d[2]  d[1]  p4    d[0]  p2    p1
///
/// The number of a position, in binary, says which parity checks include it: check `k`
/// covers every position whose number has bit `k` set, and the bits at those positions XOR
/// to 0. A power of two has a single bit set, so each parity bit belongs to exactly one
/// check, its own, which determines it:
///
///   check 0, positions 1, 3, 5, 7:  p1 = d[0] ^ d[1] ^ d[3]
///   check 1, positions 2, 3, 6, 7:  p2 = d[0] ^ d[2] ^ d[3]
///   check 2, positions 4, 5, 6, 7:  p4 = d[1] ^ d[2] ^ d[3]
///
/// This is what makes correction possible: if the bit at position `p` flips, exactly the
/// checks for the bits set in `p` fail, and read as a number they spell out `p`. Numbering
/// starts at 1 so that 0 means no error.
///
/// All bits of `data_o` XOR to 0, which determines the leading parity bit: here, it is the
/// XOR of bits 6 to 0. It tells a single error, which flips the overall parity, from a
/// double error, which does not.
///
/// The failed checks form a `ParityWidth`-bit number, which must name every position where an
/// error can occur, 1 to `CwWidth`, and 0 for no error: `2**ParityWidth >= CwWidth + 1`. The
/// parity bits are positions too, so each one added also adds a position to name.
/// `ParityWidth` is the smallest number of parity bits that is enough. Here, 2 parity bits
/// would give 4 numbers, for 6 positions and no error, too few; 3 give 8, for 7 positions and
/// no error.
module cc_ecc_encode_spec #(
  parameter  int unsigned DataWidth   = 64,
  localparam int unsigned ParityWidth = parity_width(DataWidth),
  localparam int unsigned CwWidth     = DataWidth + ParityWidth
) (
  input  logic [DataWidth-1:0] data_i,
  output logic [CwWidth:0]     data_o
);

  function automatic int unsigned parity_width(int unsigned data_width);
    int unsigned p = 1;
    while (2 ** p < data_width + p + 1) p++;
    return p;
  endfunction

  function automatic bit is_power_of_2(int unsigned n);
    return (n & (n - 1)) == 0;
  endfunction

  logic [CwWidth-1:0] code_word;

  always_comb begin
    int unsigned d;
    code_word = '0;
    // The data bits, at the positions that are not powers of two.
    d = 0;
    for (int unsigned p = 1; p <= CwWidth; p++) begin
      if (!is_power_of_2(p)) begin
        code_word[p-1] = data_i[d];
        d++;
      end
    end
    // The parity bit at position 2**k: the XOR of the data bits at the positions with bit `k`
    // set, so that all bits at those positions XOR to 0.
    for (int unsigned k = 0; k < ParityWidth; k++) begin
      for (int unsigned p = 1; p <= CwWidth; p++) begin
        if (((p >> k) & 1) && !is_power_of_2(p)) begin
          code_word[2**k - 1] ^= code_word[p-1];
        end
      end
    end
  end

  assign data_o = {^code_word, code_word};

endmodule : cc_ecc_encode_spec
