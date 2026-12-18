// Copyright 2026 ETH Zurich and University of Bologna.
// Copyright and related rights are licensed under the Solderpad Hardware
// License, Version 0.51 (the "License"); you may not use this file except in
// compliance with the License. You may obtain a copy of the License at
// http://solderpad.org/licenses/SHL-0.51. Unless required by applicable law
// or agreed to in writing, software, hardware and materials distributed under
// this License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
// CONDITIONS OF ANY KIND, either express or implied. See the License for the
// specific language governing permissions and limitations under the License.

/// Canonical executable specification of `cc_ecc_decode`, the decoder of the extended Hamming
/// code (SECDED) of `cc_ecc_encode_spec`, which explains the code and the positions.
///
/// `data_i` is a code word, possibly with errors: a Hamming code word of `CwWidth` bits, and
/// above it a leading parity bit. Bit `p - 1` of `data_i` is at position `p`.
///
/// The syndrome is the XOR of the positions that hold a 1; its bit `k` is the result of
/// check `k`. It is 0 for a code word, and flipping the bit at position `p` flips the bits set
/// in `p`, so after a single error at position `p`, it is `p`. The overall parity, the XOR
/// of all bits of `data_i`, is 0 for a code word. A single error flips it, a double error
/// does not:
///
///   syndrome  parity  error
///   0         0       none
///   0         1       single, in the leading parity bit (`parity_error_o`)
///   not 0     1       single, at position syndrome (`single_error_o`)
///   not 0     0       double (`double_error_o`), which cannot be corrected
///
/// `data_o` holds the bits at the positions that are not powers of two, in order, after the
/// bit at position syndrome, if there is one, is flipped. After a double error it is not
/// the data that was encoded.
module cc_ecc_decode_spec #(
  parameter  int unsigned DataWidth   = 64,
  localparam int unsigned ParityWidth = parity_width(DataWidth),
  localparam int unsigned CwWidth     = DataWidth + ParityWidth
) (
  input  logic [CwWidth:0]       data_i,
  output logic [DataWidth-1:0]   data_o,
  output logic [ParityWidth-1:0] syndrome_o,
  output logic                   single_error_o,
  output logic                   parity_error_o,
  output logic                   double_error_o
);

  function automatic int unsigned parity_width(int unsigned data_width);
    int unsigned p = 1;
    while (2 ** p < data_width + p + 1) p++;
    return p;
  endfunction

  function automatic bit is_power_of_2(int unsigned n);
    return (n & (n - 1)) == 0;
  endfunction

  logic parity;

  always_comb begin
    syndrome_o = '0;
    for (int unsigned p = 1; p <= CwWidth; p++) begin
      if (data_i[p-1]) syndrome_o ^= ParityWidth'(p);
    end
  end

  assign parity = ^data_i;

  assign single_error_o = parity && syndrome_o != '0;
  assign parity_error_o = parity && syndrome_o == '0;
  assign double_error_o = !parity && syndrome_o != '0;

  always_comb begin
    logic [CwWidth-1:0] corrected;
    int unsigned d;
    corrected = data_i[CwWidth-1:0];
    for (int unsigned p = 1; p <= CwWidth; p++) begin
      if (syndrome_o == p) corrected[p-1] = !corrected[p-1];
    end
    data_o = '0;
    d = 0;
    for (int unsigned p = 1; p <= CwWidth; p++) begin
      if (!is_power_of_2(p)) begin
        data_o[d] = corrected[p-1];
        d++;
      end
    end
  end

endmodule : cc_ecc_decode_spec
