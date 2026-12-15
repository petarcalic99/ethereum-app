// H9: the TRNG health-test error reaches software (crypto_top/rtl/trng.sv). Bound into trng,
// the top module; the error itself comes from the stubbed random core, so it is free.
module trng_props (
    input logic        clk,
    input logic        resetn,
    input logic        sr_hlthtest_err,
    input logic        ar_start,
    input logic [31:0] sr_rng,
    input logic        hlthtest_errof
);
    // Environment: reset in the first cycle, then released.
    reg first = 1'b1;
    always @(posedge clk) first <= 1'b0;
    always @* assume (resetn == !first);

    // Ghosts: an error has risen, and the overflow flag has fired, since software last restarted.
    reg prev_err = 1'b0, seen = 1'b0, overflowed = 1'b0;
    always @(posedge clk) begin
        prev_err <= resetn && sr_hlthtest_err;
        if (!resetn || ar_start) begin
            seen <= 1'b0; overflowed <= 1'b0;
        end else begin
            if (sr_hlthtest_err && !prev_err) seen <= 1'b1;
            if (hlthtest_errof) overflowed <= 1'b1;
        end
    end

    // H9: after an error, the error count software reads (status register bits 27:16) stays
    // non-zero until software restarts the TRNG, or else the overflow flag has fired.
    always @* if (resetn && seen) h9_error_visible: assert (sr_rng[27:16] != 12'h0 || overflowed);

    always @(posedge clk) if (resetn) c_counted: cover (sr_rng[27:16] == 12'd2);
endmodule
