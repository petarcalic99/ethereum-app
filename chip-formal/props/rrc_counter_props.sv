// H1, H2: one-way counters in the RRAM controller (rrc.sv).
// Checked on the command port into the closed RRAM macro (ip_user_*), which
// ORs the normal path (axi_*) with the boot loader (brfsm_*).
// Counter rows: 0x603D_A000-0x603D_BFFF -> info = 0, xadr[11:3] = 9'h1ED.
module rrc_counter_props (
    input wire          clktop,
    input wire          sysresetn,
    input wire          coreresetn,
    input bit   [3:0]   ip_user_cmd_i,
    input bit           ip_user_info_i,
    input bit   [11:0]  ip_user_xadr_i,
    input bit   [4:0]   ip_user_yadr_i,
    input bit   [255:0] ip_user_udin_i,
    input bit   [255:0] ahb_rd_buf,
    input bit           suicide_reg,
    input bit           oneway_counter_write_reg
);
    localparam bit [3:0] READ = 4'h1, LOAD = 4'h2, WRITE = 4'h3;

    wire gclk;  // moved to the global clock by the sby script: updates every model step

    // Checked at every model step, on what the RRAM macro sees, whatever the core reset does.
    wire        on          = sysresetn;
    wire [17:0] row         = {ip_user_info_i, ip_user_xadr_i, ip_user_yadr_i};
    wire        counter_row = !ip_user_info_i && (ip_user_xadr_i[11:3] == 9'h1ED);
    wire        loading     = (ip_user_cmd_i == LOAD);
    wire        writing     = (ip_user_cmd_i == WRITE);

    // H1: outside the wipe, only the counter path loads or writes a counter
    // row, and the value it loads is the value read back + 1.
    always @* begin
        if (on && !suicide_reg && counter_row) begin
            if (loading) begin
                h1_load_by_counter:  assert (oneway_counter_write_reg);
                h1_load_plus_one:    assert (ip_user_udin_i == ahb_rd_buf + 256'h1);
            end
            if (writing)
                h1_write_by_counter: assert (oneway_counter_write_reg);
        end
    end

    // H2a: in one counter update, the load and the write go to the row that was read.
    reg        have_read = 1'b0;
    reg [17:0] read_row  = 18'h0;
    always @(posedge gclk) begin
        if (!oneway_counter_write_reg || suicide_reg)
            have_read <= 1'b0;
        else if (ip_user_cmd_i == READ) begin
            have_read <= 1'b1;
            read_row  <= row;
        end
    end

    always @* begin
        if (on && oneway_counter_write_reg && !suicide_reg && (loading || writing)) begin
            h2_read_first: assert (have_read);
            h2_same_row:   assert (row == read_row);
        end
    end

    // Covers: the checks are not vacuous.
    always @* begin
        if (on && coreresetn) begin
            c_counter_load:  cover (loading && counter_row && oneway_counter_write_reg);
            c_counter_write: cover (writing && counter_row && oneway_counter_write_reg && have_read);
            c_normal_write:  cover (writing && !oneway_counter_write_reg && !suicide_reg);
        end
    end
endmodule

// H2b: the boot loader and the normal path never drive the RRAM port at once.
module rrc_boot_props (
    input wire          clktop,
    input wire          sysresetn,
    input bit   [3:0]   axi_cmd,
    input bit           axi_info,
    input bit   [11:0]  axi_xadr,
    input bit   [4:0]   axi_yadr,
    input bit   [3:0]   brfsm_cmd,
    input bit           brfsm_info,
    input bit   [11:0]  brfsm_xadr,
    input bit   [4:0]   brfsm_yadr
);
    always @* begin
        if (sysresetn) begin
            if (brfsm_cmd != 4'h0)
                h2_boot_alone: assert (axi_cmd == 4'h0 && axi_xadr == 12'h0 && axi_yadr == 5'h0 && !axi_info);
            if (axi_cmd != 4'h0)
                h2_bus_alone:  assert (brfsm_cmd == 4'h0 && brfsm_xadr == 12'h0 && brfsm_yadr == 5'h0 && !brfsm_info);
        end
    end

    always @(posedge clktop) if (sysresetn) c_boot_reading: cover (brfsm_cmd == 4'h1);
endmodule
