// Clean-bus assumptions, so traces show what plain software does (used by the 'chip' tasks):
//  - the AHB write data holds between rising edges of clktop (the bus is synchronous to it, and
//    AHB keeps hwdata stable through wait states);
//  - the RRC control register rrccr is written only while the array port is idle (one CPU doing
//    one access at a time: no RRAM transfer, no ACRAM update in progress);
//  - the AXI attributes the controller latched (AxPROT, vex_mm) belong to the transfer in flight:
//    they change only while the controller is idle with no command pending (the AXI->AHB bridge is
//    stubbed, so without this they could change between the check and the RRAM command);
//  - likewise the core-user ids.
module rrc_clean_bus (
    input wire          clktop,
    input bit   [31:0]  rrccr,
    input bit   [2:0]   rrcfsm,
    input bit           ahb_array_write_reg,
    input bit           acram_wrbusy,
    input bit   [63:0]  ahb_hwdata,
    input bit   [2:0]   axprot_reg,
    input bit           vex_mm_reg,
    input wire  [7:0]   coreuser_vex,
    input wire  [7:0]   coreuser_cm7,
    input wire  [7:0]   sceuser
);
    wire gclk;
    reg [3:0]  step = 0;
    reg        last_clk;
    reg [63:0] last_hwdata;
    reg [31:0] last_rrccr;
    reg [2:0]  last_prot;
    reg        last_mm;
    reg [23:0] last_users;
    always @(posedge gclk) begin
        if (step != 4'hF) step <= step + 1;
        last_clk <= clktop; last_hwdata <= ahb_hwdata; last_rrccr <= rrccr;
        last_prot <= axprot_reg; last_mm <= vex_mm_reg;
        last_users <= {coreuser_vex, coreuser_cm7, sceuser};
    end
    always @* if (step != 0) begin
        if (!(clktop && !last_clk)) assume (ahb_hwdata == last_hwdata);
        if (rrccr != last_rrccr) assume (rrcfsm == 3'h0 && !ahb_array_write_reg && !acram_wrbusy);
        if (axprot_reg != last_prot || vex_mm_reg != last_mm) assume (rrcfsm == 3'h0 && !ahb_array_write_reg);
        // the CPUs' core-user ids (set from the running process) do not change under a pending transfer
        if ({coreuser_vex, coreuser_cm7, sceuser} != last_users) assume (rrcfsm == 3'h0 && !ahb_array_write_reg);
    end
endmodule
