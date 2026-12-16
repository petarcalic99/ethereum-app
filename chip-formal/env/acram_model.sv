// Access-control RAM (2K x 64 single-port SRAM, the slot rule table), modelled instead of stubbed.
// Watched-row abstraction: the model stores one row, at a free address 'wa' fixed for the whole
// trace; a read of any other row returns a free value. Because 'wa' can be any row, a property
// about the watched row holds for every row. 'word' starts free: any rule table boot could load.
// Same protocol as the macro: active-low cen and gwen, write and synchronous read on the clock edge,
// q held between reads.
module acram2kx64 (output logic [63:0] q, input logic clk, cen, gwen, input logic [10:0] a, input logic [63:0] d, input logic [15:0] trm);
    logic [10:0] wa;        // no reset, no init: a free constant
    logic [63:0] word;      // the watched row
    logic [63:0] other;     // undriven: free every step
    logic [63:0] q_r;
    always @(posedge clk) begin
        wa <= wa;
        if (!cen && !gwen && a == wa) word <= d;
        if (!cen && gwen) q_r <= (a == wa) ? word : other;
    end
    assign q = q_r;
endmodule
