// H10: a watchdog timeout resets the chip. The watchdog's reset (wdg_intf.wdgrst) is
// registered as wdtresetn in soc_top.sv:519 and feeds input 3 of the core reset generator
// (sysctrl.sv:803). This checks that generator, the real resetgen from sysctrl.sv, built as
// coreresetgen is: 5 inputs, reset held for RCUEXTCNT = 2048 cycles.
module h10_top (
    input logic       clk,
    input logic       resetn,
    input logic [0:4] resetnin,
    input logic       cmsatpg
);
    localparam int EXTCNT = 2048;
    logic resetnout;
    resetgen #(.ICNT(5), .EXTCNT(EXTCNT)) coreresetgen (.clk, .cmsatpg, .resetn, .resetnin, .resetnout);

    wire wdtresetn = resetnin[3];
    always @* assume (!cmsatpg);   // no scan test

    // Ghosts: the watchdog has fired, and clock edges since it was last released.
    reg        wd_seen   = 1'b0;
    reg [11:0] since_rel = 12'd0;
    always @(posedge clk) begin
        if (!wdtresetn) begin
            wd_seen   <= 1'b1;
            since_rel <= 12'd0;
        end else if (since_rel != 12'hFFF) begin
            since_rel <= since_rel + 12'd1;
        end
    end

    // H10: once the watchdog fires, the core is held in reset until 2048 clock edges
    // after the watchdog lets go (longer if another reset source is also active).
    always @* if (wd_seen && since_rel < EXTCNT) h10_watchdog_resets: assert (!resetnout);

    // Helper facts for the k-induction proof (also checked): the generator's counter never
    // runs ahead of the ghost count, and its output only releases 2048 edges after the watchdog.
    wire [10:0] cnt = coreresetgen.resetextcnt;
    always @* if (wd_seen) begin
        h10_helper_count:   assert ({1'b0, cnt} <= since_rel);
        if (coreresetgen.resetext)
            h10_helper_release: assert (since_rel >= EXTCNT);
    end

    always @(posedge clk) c_held: cover (wd_seen && since_rel == 12'd5 && !resetnout);
endmodule
