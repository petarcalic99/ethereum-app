// H5: trust ends with secure mode. sce_ts (sce_sec.sv) holds one trust bit per key,
// set when an HMAC check of that key passes in secure mode. sce.sv:294 connects its
// reset to the chip reset, not to the reset sce_sec raises when secure mode ends.
// Expected to fail: a bit proven in secure mode stays set after the engine leaves it.
module h5_top (
    input bit         clk,
    input bit         resetn,
    input bit  [1:0]  scemode,
    input wire        hmac_pass,
    input wire        hmac_fail,
    input wire [9:0]  hmac_kid
);
    // soc_coresub.sv:517 builds the engine with 256 trust bits; the top one (key 255) is tied to 1.
    wire [255:0] ts;
    sce_ts #(.TSC(256)) ts_i (.clk, .resetn, .scemode, .hmac_pass, .hmac_fail, .hmac_kid, .ts);

    // Environment: reset in the first cycle, then the chip reset stays released.
    reg first = 1'b1;
    always @(posedge clk) first <= 1'b0;
    always @* assume (resetn == !first);

    // Cycles since the engine left secure mode (0 = in secure mode or never left).
    reg       was_sec    = 1'b0;
    reg [1:0] since_left = 2'd0;
    always @(posedge clk) begin
        was_sec <= scemode[1];
        if (scemode[1])          since_left <= 2'd0;
        else if (was_sec)        since_left <= 2'd1;
        else if (since_left != 0 && since_left != 2'd3) since_left <= since_left + 2'd1;
    end

    // One cycle after leaving secure mode, every proven key is forgotten (bit 255 is tied to 1).
    always @* if (resetn && since_left == 2'd2) h5_trust_cleared: assert (ts[254:0] == '0);

    always @(posedge clk) if (resetn) c_trust_set: cover (ts[5] && scemode[1]);
endmodule
