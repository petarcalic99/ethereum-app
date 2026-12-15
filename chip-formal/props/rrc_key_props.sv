// H3, H4: key slots in the RRAM controller (rrc.sv). Key slots are the rows at 0x603F_xxxx.
// The slot rules come from the access-control RAM (acram), which is closed and stubbed,
// so they can hold any value: the checks hold for every possible rule table.
module rrc_key_props (
    input wire          clktop,
    input wire          sysresetn,
    input bit   [2:0]   rrcfsm,
    input bit   [3:0]   ip_user_cmd_i,
    input bit           ip_user_info_i,
    input bit   [11:0]  ip_user_xadr_i,
    input bit           suicide_reg,
    input bit           oneway_counter_write_reg,
    input bit           keysel,
    input bit           key_access_error,
    input bit           ahb_read_flag,
    input bit           cmd_user_write_dis,
    input bit           rram_write_run,
    input bit           rram_load_run,
    input bit   [63:0]  hrdata,
    input wire  [255:0] trustkey,
    input bit   [7:0]   akeyid,
    input bit   [7:0]   userid_k,
    input bit   [31:0]  haddr_reg,
    input bit           data_op
);
    localparam bit [3:0] LOAD = 4'h2, WRITE = 4'h3;

    // A key-slot row at the RRAM port: 0x603F_xxxx -> info = 0, xadr[11:6] = 6'h3F.
    wire key_row = !ip_user_info_i && (ip_user_xadr_i[11:6] == 6'h3F);
    wire storing = (ip_user_cmd_i == LOAD) || (ip_user_cmd_i == WRITE);

    // H3a: a refused read of a key slot hands the bus zeros.
    always @* begin
        if (sysresetn && key_access_error && ahb_read_flag)
            h3_read_zero: assert (hrdata == 64'h0);
    end

    // H3b: a refused write never reaches the RRAM. The controller decides when it
    // leaves idle (state 0); remember whether the bus command was refused at that moment.
    reg refused_at_start = 1'b0;
    always @(posedge clktop) if (rrcfsm == 3'h0) refused_at_start <= cmd_user_write_dis;

    always @* begin
        if (sysresetn && storing && key_row && !oneway_counter_write_reg && !suicide_reg)
            h3_no_write: assert (!refused_at_start);
    end

    // H4: a key slot that has an owner and is linked to key k can be used only while
    // trust bit k is set. Exceptions written into rrc.sv: slots 0 and 1 (the first 64 bytes).
    wire needs_trust = keysel && (userid_k[7:4] != 4'h0) && (haddr_reg[15:6] != 10'h0)
                       && !trustkey[akeyid];

    always @* begin
        if (sysresetn && ahb_read_flag && needs_trust) begin
`ifdef KEY_FETCH
            // Any read, instruction fetches included. Fails: rrc.sv:717 checks the key rules
            // only for data accesses (data_op), so a fetch from a key slot is never refused.
            h4_read_needs_trust:      assert (hrdata == 64'h0);
`endif
            if (data_op)
                h4_data_read_needs_trust: assert (hrdata == 64'h0);
        end
    end

    reg untrusted_at_start = 1'b0;
    always @(posedge clktop) if (rrcfsm == 3'h0) untrusted_at_start <= needs_trust && data_op;

    always @* begin
        if (sysresetn && storing && key_row && !oneway_counter_write_reg && !suicide_reg)
            h4_write_needs_trust: assert (!untrusted_at_start);
    end

    // Covers: a refused read, a refused write command, and an allowed key-slot write.
    always @(posedge clktop) begin
        if (sysresetn) begin
            c_refused_read:  cover (key_access_error && ahb_read_flag);
            c_refused_write: cover (rrcfsm == 3'h0 && (rram_write_run || rram_load_run) && keysel && cmd_user_write_dis);
            c_trusted_read:  cover (ahb_read_flag && keysel && (haddr_reg[15:6] != 10'h0) && (userid_k[7:4] != 4'h0) && data_op && !key_access_error && trustkey[akeyid] && hrdata != 64'h0);
            c_allowed_write: cover (ip_user_cmd_i == WRITE && key_row && !oneway_counter_write_reg && !suicide_reg);
        end
    end
endmodule
