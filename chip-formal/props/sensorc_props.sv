// H6: a voltage alarm resets the chip (sensorc.sv). Bound into sensorc, which is the
// top module, so its register bus and sensor inputs are free. resetn is porresetn
// (secsub.sv:73): only power-on resets the sensor controller, so its masks survive
// the system reset that vdresetn triggers (sysctrl.sv:794).
module sensorc_props #(parameter VDC = 8) (
    input bit             clk,
    input bit             clksys,
    input bit             resetn,
    input bit             cmsatpg,
    input logic [VDC-1:0] cr_vdmask1,
    input logic [VDC-1:0] vdflag,
    input logic           vdresetn
);
    wire gclk;  // moved to the global clock by the sby script: updates every model step

    // Environment: power-on reset for the first steps while both clocks tick, then released.
    reg [2:0] step = 3'd0;
    always @(posedge gclk) if (step != 3'd7) step <= step + 3'd1;
    always @* begin
        if (step < 3'd4) assume (!resetn && clk == step[0] && clksys == step[0]);
        else             assume (resetn);
        assume (!cmsatpg);
    end

    // Two edges of clksys after an alarm, with the reset masks as they were at the alarm.
    reg all_on_1 = 0, all_on_2 = 0, one_off_1 = 0, one_off_2 = 0;
    always @(posedge clksys) begin
        all_on_1  <= resetn && (cr_vdmask1 == '0) && (|vdflag);
        all_on_2  <= all_on_1;
        one_off_1 <= resetn && $onehot(cr_vdmask1) && (|(vdflag & ~cr_vdmask1));
        one_off_2 <= one_off_1;
    end

    // H6: with every sensor's reset enabled, an alarm resets the chip.
    always @* if (all_on_2) h6_alarm_resets: assert (!vdresetn);

    // H6b: masking one sensor leaves the others able to reset the chip.
    // Expected to fail: sensorc tests the whole mask as one condition (cr_vdmask1 ? '1 : ~vdflag).
`ifdef MASK_ONE
    always @* if (one_off_2) h6_others_still_reset: assert (!vdresetn);
`endif

    always @(posedge clksys) if (resetn) c_alarm_reset: cover (all_on_2 && !vdresetn);
endmodule
