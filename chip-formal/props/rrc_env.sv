// Environment for the rrc checks: what the rest of the chip guarantees.
//   POSTBOOT = 1: start right after the boot load (brfsm done, controller idle),
//                 with a short core reset; RRAM rule contents and all other state free.
//   POSTBOOT = 0: start at power-on with both resets held while the clocks tick.
// In both, the system reset is not asserted again after the start.
// Scenario defines (sby tasks): CORE_RESETS, COUNTER_EVENTS, ANY_DIVIDER, SHORT_READY, SLOW_BUS.
module rrc_env #(
    parameter bit POSTBOOT = 1
)(
    input wire clktop,
    input wire clken,
    input wire clksys,
    input wire hclk,
    input wire sysresetn,
    input wire coreresetn,
    input reg  brdone,
    input bit [3:0] brfsm,
    input bit [2:0] rrcfsm,
    input bit  oneway_counter_write_reg,
    input bit  suicide_reg,
    input bit  suicide_start,
    input cms_pkg::cmscode_e cmscode,
    input wire cmsatpg,
    input wire cmsbist,
    input bit  [3:0] ip_user_cmd_i,
    input bit  trc_dout_ready,
    input bit  trc_busy,
    input logic trc_dout_ready_eco_undft,
    input bit  rramclk0,
    input wire [15:0] evin,
    input bit  [4:0] rrcfd,
    input wire        ahb_hsel,
    input wire [1:0]  ahb_htrans,
    input wire [31:0] ahb_haddr
);
    // Registers here are clocked by gclk; the sby script moves them to the
    // global clock, so they update at every model step.
    wire gclk;

    reg [3:0] step = 0;
    always @(posedge gclk) if (step != 4'hF) step <= step + 1;

    // Closed RRAM macro (stubbed, outputs free). Minimal protocol assumed for it:
    //  - it is synchronous to its clock rramclk0: it samples a command and changes
    //    its outputs only on a rising edge of rramclk0;
    //  - it takes a command only while idle (not busy, no data ready), and
    //    raises "data ready" at most once per read command it took;
    //  - "data ready" stays high for at least two RRAM clock edges (the controller
    //    registers it one RRAM clock late; with a one-clock pulse it re-issues READ:
    //    see the 'shortready' task).
    reg       last_mclk  = 1'b0;
    reg [3:0] last_cmd   = 4'h0;
    reg       last_ready = 1'b0;
    reg       last_busy  = 1'b0;
    reg       read_seen  = 1'b0;
    reg       ready_held = 1'b0;   // "data ready" has stayed high across one RRAM clock edge
    wire mclk_rise  = rramclk0 && !last_mclk;
    wire ready_rise = trc_dout_ready && !last_ready;
    // A command is taken only when the macro is idle (not busy, no data ready)
    // and not on the edge where it raises "data ready".
    wire new_read   = mclk_rise && last_cmd == 4'h1 && !last_busy && !last_ready;
    always @(posedge gclk) begin
        last_mclk  <= rramclk0;
        last_cmd   <= ip_user_cmd_i;
        last_ready <= trc_dout_ready;
        last_busy  <= trc_busy;
        // Each "data ready" answers the one pending read.
        if (ready_rise)    read_seen <= 1'b0;
        else if (new_read) read_seen <= 1'b1;
        if (!trc_dout_ready) ready_held <= 1'b0;
        else if (mclk_rise && last_ready) ready_held <= 1'b1;
    end
    always @* begin
        if (step != 0 && !mclk_rise) assume (trc_dout_ready == last_ready && trc_busy == last_busy);
        if (ready_rise) assume (read_seen || new_read);
`ifndef SHORT_READY
        if (last_ready && !trc_dout_ready) assume (ready_held);
`endif
    end

    // Bus clock enable (soc_coresub: clken = aximclken & fclken, set by the fixed clock
    // ratio; Xous bao1x-hal clocks.rs uses fclk:aclk = 2:1). Assumed: clken is high on
    // at least one of any four consecutive rising edges of clktop. clken comes from a
    // register clocked by clktop, so it changes only on a rising edge of clktop.
    reg       last_clktop = 1'b0;
    reg       last_clken  = 1'b0;
    reg [1:0] edges_off   = 2'd0;   // rising edges of clktop since clken was last seen high
    wire clktop_rise = clktop && !last_clktop;
    always @(posedge gclk) begin
        last_clktop <= clktop;
        last_clken  <= clken;
        if (clktop_rise) edges_off <= clken ? 2'd0 : (edges_off == 2'd3 ? 2'd3 : edges_off + 2'd1);
    end
`ifndef SLOW_BUS
    always @* if (clktop_rise && edges_off == 2'd3) assume (clken);
    always @* if (step != 0 && !clktop_rise) assume (clken == last_clken);
`endif

    localparam bit [3:0] RESET_STEPS = POSTBOOT ? 4'd4 : 4'd12;

    always @* begin
        // Hold the reset(s) for the first steps while the main clocks tick.
        if (step < RESET_STEPS) begin
            assume (!coreresetn);
            if (!POSTBOOT) assume (!sysresetn);
            assume (clktop == step[0] && clksys == step[0] && hclk == step[0]);
        end else begin
            assume (sysresetn);
        end

        if (POSTBOOT) begin
            assume (sysresetn);
`ifndef CORE_RESETS
            // No core reset (watchdog, software) after the start.
            if (step >= RESET_STEPS) assume (coreresetn);
`endif
            // Every other register starts at 0 ('bit' variables); the sby script frees
            // the boot loader's registers, and here they start in the finished state.
            // The RRAM macro is idle with no data ready, and the controller's copy of
            // "data ready" agrees (it is a 'logic' register, so its start value is free).
            if (step == 0)
                assume (brfsm == 4'h5 && brdone && rrcfsm == 3'h0
                        && !oneway_counter_write_reg && !suicide_reg && !suicide_start
                        && !trc_dout_ready && !trc_busy && !trc_dout_ready_eco_undft);
        end

        // sysctrl.sv: the core reset generator takes sysresetn and
        // cmsresetn = (cmscode == CMS_USER) & brdone, so software runs only
        // after the system reset is released and the boot load is done.
        if (coreresetn) assume (sysresetn && brdone);

        // The RRAM clock divider (rrcfd, reset value 7: RRAM clock = controller clock / 8)
        // keeps its reset value; Xous never writes it. The 'fastclock' task lets software set any value.
`ifndef ANY_DIVIDER
        // (After the first steps: the formal copy uses synchronous resets, so the register
        // reaches its reset value once the bus clock has ticked under reset.)
        if (step >= RESET_STEPS) assume (rrcfd == 5'h7);
`endif

`ifndef COUNTER_EVENTS
        // Counters are bumped over the bus only (what the signer does); event-driven
        // updates (evc.sv -> evin, enabled by rrccr[31:16]) do not fire.
        assume (evin == 16'h0);
`endif

        // The system bus sends this controller only its own window (daric_cfg_pkg.sv: RRAM at
        // 0x6000_0000-0x603F_FFFF, info rows from 0x6040_0000). The controller itself ignores
        // the top address bits, so without this a far-away address would alias a counter row.
        if (ahb_hsel && ahb_htrans[1]) assume (ahb_haddr[31:23] == 9'h0C0);

        // The signer runs in user mode: no scan test, no self-test, no self-destruct mode.
        // (The published chip-mode codes are redacted, so the mode is fixed here, not derived.)
        assume (cmscode == cms_pkg::CMS_USER && !cmsatpg && !cmsbist);
    end
endmodule
