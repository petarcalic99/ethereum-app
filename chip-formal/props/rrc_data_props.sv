// H13: data slots (0x603E_xxxx, where the keystore keeps the signer's seed), checked against the
// modelled access-control RAM (env/acram_model.sv) rather than a free rule table.
// The watched ACRAM row 'wa' holds the rules of the slot pair at 0x603E_0000 + wa*64 (wa < 1024).
module rrc_data_props (
    input wire          clktop,
    input wire          sysresetn,
    input bit   [2:0]   rrcfsm,
    input bit   [3:0]   ip_user_cmd_i,
    input bit           ip_user_info_i,
    input bit   [11:0]  ip_user_xadr_i,
    input bit   [4:0]   ip_user_yadr_i,
    input bit           suicide_reg,
    input bit           oneway_counter_write_reg,
    input bit           prog_only_data_write_reg,
    input bit           datasel,
    input bit           data_access_error,
    input bit           ahb_read_flag,
    input bit           ahb_write_flag,
    input bit   [31:0]  haddr_reg,
    input bit   [3:0]   hauser_reg,
    input bit   [2:0]   axprot_reg,
    input bit   [63:0]  hrdata,
    input logic [10:0]  wa,
    input logic [63:0]  word
);
    localparam bit [3:0] LOAD = 4'h2, WRITE = 4'h3;

    // H13a: a refused data-slot read hands the bus zeros.
    always @* if (sysresetn && data_access_error && ahb_read_flag)
        h13_read_zero: assert (hrdata == 64'h0);

    // H13b: a data slot whose live rule has an owner and "core write disabled" is never stored to
    // by a CPU (VexRiscv or CM7) data write. The rule is read from the modelled ACRAM itself,
    // not from the controller's copy, so a stale or mis-addressed look-up would show here.
    wire [31:0] rule      = haddr_reg[5] ? word[63:32] : word[31:0];
    wire watched          = (haddr_reg[31:16] == 16'h603E) && (haddr_reg[16:6] == wa);
    wire core_master      = (hauser_reg == AMBAID4_CM7A) || (hauser_reg == AMBAID4_VEXI) || (hauser_reg == AMBAID4_VEXD);
    wire locked           = (rule[23:20] != 4'h0) && rule[1];
    // the command at the RRAM port is for this access's row (0x603E_xxxx -> info 0, xadr[11:6] = 3E)
    wire this_row         = !ip_user_info_i && ip_user_xadr_i == haddr_reg[21:10] && ip_user_yadr_i == haddr_reg[9:5];
    wire storing          = (ip_user_cmd_i == LOAD) || (ip_user_cmd_i == WRITE);

`ifndef WRITE_ONLY
    always @* if (sysresetn && storing && this_row && watched && !oneway_counter_write_reg && !suicide_reg
                  && ahb_write_flag && core_master && !axprot_reg[2])
        h13_locked_slot_not_stored: assert (!locked);
`endif

    // H13b, commit only: the same, for the commit command alone (WRITE), the one that changes the stored row.
    always @* if (sysresetn && ip_user_cmd_i == WRITE && this_row && watched && !oneway_counter_write_reg && !suicide_reg
                  && ahb_write_flag && core_master && !axprot_reg[2])
        h13_locked_slot_not_committed: assert (!locked);

    always @(posedge clktop) if (sysresetn) begin
        c_refused_data_read:  cover (data_access_error && ahb_read_flag && hrdata == 64'h0 && datasel);
        c_data_write:         cover (storing && this_row && watched && core_master && !axprot_reg[2] && !locked && rule[23:20] != 4'h0);
        c_prog_only_write:    cover (storing && this_row && watched && prog_only_data_write_reg);
    end
endmodule
