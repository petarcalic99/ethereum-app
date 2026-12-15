// H8: a stuck noise source is caught (crypto_trng/rtl/healthtest.v, a repetition-count test).
// healthtest is the top module, so every input is free: the noise bits, when they are valid,
// and the configured run length L. Software sets L and the enable once, so they stay constant.
module healthtest_props (
    input wire       clk,
    input wire       rstn,
    input wire       digi_data_out,
    input wire       digi_data_vld,
    input wire       healthtest_en,
    input wire [5:0] healthtest_length,
    input wire       healthtest_err
);
    // Environment: reset in the first cycle, then released; enable on and L fixed.
    reg first = 1'b1;
    always @(posedge clk) first <= 1'b0;
    reg [5:0] len0 = 6'd0;
    always @(posedge clk) if (first) len0 <= healthtest_length;
    always @* begin
        assume (rstn == !first);
        assume (healthtest_en);
        if (!first) assume (healthtest_length == len0);
    end

    // Ghost: how many valid samples in a row equal the one before (the test starts from 0).
    reg       last = 1'b0;
    reg [6:0] run  = 7'd0;
    wire same = digi_data_vld && (digi_data_out == last);
    always @(posedge clk) begin
        if (rstn && digi_data_vld) begin
            last <= digi_data_out;
            run  <= same ? (run == 7'h7F ? run : run + 7'd1) : 7'd0;
        end
    end

    // A sample that repeats the previous one for the (L+1)-th time in a row.
    reg stuck = 1'b0, prev_err = 1'b0;
    always @(posedge clk) begin
        stuck    <= !first && same && (run >= {1'b0, healthtest_length});
        prev_err <= healthtest_err;
    end

    // H8: a stuck noise source raises the error flag.
    always @* if (!first && stuck) h8_stuck_caught: assert (healthtest_err);
    // H8b: no false alarm: the flag rises only after such a run.
    always @* if (!first && healthtest_err && !prev_err) h8_no_false_alarm: assert (stuck);

    always @(posedge clk) if (!first) c_caught: cover (healthtest_err && healthtest_length == 6'd3);
endmodule
