// Formal models of the clock cells in baochip-1x rtl/modules/model/rtl/icg.v.
// There, ICG has a body only under FPGA, SIM or SYN, so in a formal build its
// output is undriven and every gated clock becomes a free signal. This file
// replaces icg.v with the standard behaviour of each cell.

// Integrated clock gate: the enable is latched while the clock is low,
// so the gated clock only ever gives whole pulses.
module ICG (input wire CK, input wire EN, input wire SE, output wire CKG);
    reg en_latched;
    always @* if (!CK) en_latched = EN | SE;
    assign CKG = CK & en_latched;
endmodule

module CLKCELL_BUF (input wire A, output wire Z);
    assign Z = A;
endmodule

module CLKCELL_MUX2 (input wire A, input wire B, input wire S, output wire Z);
    assign Z = S ? B : A;
endmodule
