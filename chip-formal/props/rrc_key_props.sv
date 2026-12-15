// H3: key slots in the RRAM controller (rrc.sv). Key slots are the rows at 0x603F_xxxx.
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
    input bit   [63:0]  hrdata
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

    // Covers: a refused read, a refused write command, and an allowed key-slot write.
    always @(posedge clktop) begin
        if (sysresetn) begin
            c_refused_read:  cover (key_access_error && ahb_read_flag);
            c_refused_write: cover (rrcfsm == 3'h0 && (rram_write_run || rram_load_run) && keysel && cmd_user_write_dis);
            c_allowed_write: cover (ip_user_cmd_i == WRITE && key_row && !oneway_counter_write_reg && !suicide_reg);
        end
    end
endmodule
