// H12: the live slot rules (the access-control RAM, ACRAM) change only through the boot load or a
// config-area write (0x603D_C000-0x603D_FFFF) that the controller allows.
// The ACRAM is modelled (env/acram_model.sv): 'word' is the watched row 'wa', any row of the table.
module rrc_acl_props (
    input wire          clktop,
    input wire          sysresetn,
    input bit   [3:0]   brfsm,
    input bit   [2:0]   rrcfsm,
    input bit           rram_write_run,
    input bit           rramcfg_vld,
    input bit           cmd_user_write_dis,
    input bit           cfg_access_error,
    input bit   [3:0]   ip_user_cmd_i,
    input bit           suicide_reg,
    input bit           trc_dout_ready_done,
    input bit           ahb_read_flag,
    input bit           data_access_error,
    input bit           datasel,
    input bit   [31:0]  haddr_reg,
    input bit   [3:0]   hauser_reg,
    input bit   [7:0]   coreuser_in,
    input bit   [2:0]   axprot_reg,
    input bit           vex_mm_reg,
    input bit   [63:0]  hrdata,
    input bit   [31:0]  rrccr,
    input bit   [31:0]  hwaddr_reg,
    input bit           acram_wrbusy,
    input logic [10:0]  wa,
    input logic [63:0]  word
);
    localparam bit [3:0] LOAD = 4'h2, WRITE = 4'h3;

    // Global-clock ghosts (every model step).
    wire gclk;
    reg [3:0]  step = 0;
    reg [63:0] last_word;
    reg [3:0]  last_brfsm;
    always @(posedge gclk) begin
        if (step != 4'hF) step <= step + 1;
        last_word  <= word;
        last_brfsm <= brfsm;
    end
    wire rule_changed = (step != 0) && (word != last_word);

    // The controller's verdict on the latest config-area write command (0x9528 with rrccr[1] set).
    reg cfg_allowed = 1'b0, refused_cfg_seen = 1'b0, allowed_cfg_seen = 1'b0, rram_written = 1'b0;
    reg [8:0] cfg_row = 9'h0;   // config row (32 bytes = 4 ACRAM words) the latest command addressed
    always @(posedge clktop) begin
        // the command that starts an ACRAM update (the fixed RTL ignores commands during one)
        if (rram_write_run && rramcfg_vld && !acram_wrbusy) begin
            cfg_allowed <= !cmd_user_write_dis;
            cfg_row     <= hwaddr_reg[13:5];
        end
        if (rram_write_run && rramcfg_vld && cmd_user_write_dis) refused_cfg_seen <= 1'b1;
        if (rram_write_run && rramcfg_vld && !cmd_user_write_dis) allowed_cfg_seen <= 1'b1;
        if ((ip_user_cmd_i == LOAD || ip_user_cmd_i == WRITE) && !suicide_reg) rram_written <= 1'b1;
    end

    // H12 (fails on the chip RTL: F6; holds on env/rrc_fixed.sv): a rule row changes only
    // in the boot load, or through an allowed config command addressed to that very row.
    always @* if (sysresetn && rule_changed)
        h12_rule_change_authorized: assert (last_brfsm == 4'h4 || (cfg_allowed && wa[10:2] == cfg_row));

    // End-to-end: the same master, same data slot, same access type is refused, then a refused
    // config write (the RRAM is never written) and the same read is allowed and returns data.
    reg        seen_refused_read = 1'b0;
    reg [31:0] id_addr;  reg [3:0] id_hauser;  reg [7:0] id_coreuser;  reg [2:0] id_prot;  reg id_mm;
    reg        new_read_done = 1'b0;
    wire watched_data_slot = datasel && (haddr_reg[16:6] == wa);
    always @(posedge clktop) begin
        if (!seen_refused_read && !refused_cfg_seen && ahb_read_flag && watched_data_slot && data_access_error) begin
            seen_refused_read <= 1'b1;
            id_addr <= haddr_reg; id_hauser <= hauser_reg; id_coreuser <= coreuser_in;
            id_prot <= axprot_reg; id_mm <= vex_mm_reg;
        end
        if (refused_cfg_seen && rrcfsm == 3'h1 && trc_dout_ready_done) new_read_done <= 1'b1;
    end
    // CPU masters only (VexRiscv data, CM7): their check depends on exactly these fields; the crypto
    // engine's also depends on mode_sec and the AXI id, which are not tracked here.
    wire cpu_master  = hauser_reg == AMBAID4_VEXD || hauser_reg == AMBAID4_CM7A;
    wire same_access = cpu_master && haddr_reg == id_addr && hauser_reg == id_hauser && coreuser_in == id_coreuser
                       && axprot_reg == id_prot && vex_mm_reg == id_mm;

    // 'rule_changed' is a one-step pulse: these covers are checked at every step.
    always @* if (sysresetn) begin
        c_allowed_cfg_change:  cover (rule_changed && cfg_allowed);
        c_refused_cfg_change:  cover (rule_changed && !cfg_allowed && refused_cfg_seen && !allowed_cfg_seen && !rram_written);
        // Owner field of the watched slot cleared to 0 by a refused write: every check off for it.
        c_owner_cleared:       cover (rule_changed && refused_cfg_seen && !allowed_cfg_seen && !rram_written && !cfg_allowed
                                      && last_word[23:20] != 4'h0 && word[23:20] == 4'h0);
    end
    always @(posedge clktop) if (sysresetn) begin
        c_refused_cfg_write:   cover (rram_write_run && rramcfg_vld && cmd_user_write_dis && cfg_access_error);
        c_bypass_read:         cover (seen_refused_read && refused_cfg_seen && !allowed_cfg_seen && !rram_written && new_read_done
                                      && rrcfsm == 3'h0 && ahb_read_flag && same_access
                                      && !data_access_error && hrdata != 64'h0);
    end
endmodule
