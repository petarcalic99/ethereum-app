// H7: the crypto engine's memory access check (scedma_ac.sv) reports what it refuses.
// Every input is free: any access rules, any requests on any of the 8 channels.
module h7_top
    import scedma_pkg::*;
(
    input  logic                     clk,
    input  logic                     resetn,
    input  logic                     acenable,
    input  logic [31:0][0:7]         nvracrules,
    input  chnlreq_t [0:CHNLACCNT-1] chnlinreq,
    input  chnlres_t [0:CHNLACCNT-1] chnloutres
);
    chnlres_t [0:CHNLACCNT-1] chnlinres;
    chnlreq_t [0:CHNLACCNT-1] chnloutreq;
    logic     [0:CHNLACCNT-1] acerr;

    scedma_ac ac (.clk, .resetn, .acenable, .nvracrules, .chnlinreq, .chnlinres,
                  .chnloutreq, .chnloutres, .acerr);

    // Environment: reset in the first cycle, then released.
    reg first = 1'b1;
    always @(posedge clk) first <= 1'b0;
    always @* assume (resetn == !first);

`ifdef FLAGDEAD
    // The finding stated for all time: the access-error flags never rise, whatever happens.
    always @* if (resetn) h7_flag_never_rises: assert (acerr == '0);
`endif

    generate
        for (genvar i = 0; i < CHNLACCNT; i++) begin : ch
            // A request the check blocked: asked for, but not passed on to memory.
            wire blocked_rd = chnlinreq[i].segrd && !chnloutreq[i].segrd;
            wire blocked_wr = chnlinreq[i].segwr && !chnloutreq[i].segwr;

            reg was_blocked = 1'b0;
            always @(posedge clk) was_blocked <= resetn && (blocked_rd || blocked_wr);

            // H7: a refused access raises the error flag on the next cycle. Expected to fail.
`ifdef ERRFLAG
            always @* if (resetn && was_blocked) h7_error_raised: assert (acerr[i]);
`endif

            // H7b: a refused read returns zeros and does not stall the engine.
            always @* if (blocked_rd) h7_read_zero: assert (chnlinres[i].segrdat == '0 && chnlinres[i].segready);

            always @(posedge clk) if (resetn) c_blocked: cover (blocked_rd);
            // Can the error flag rise at all? Unreachable: scedma_ac.sv:60 masks the request first.
            always @(posedge clk) if (resetn) c_error_flag: cover (acerr[i]);
        end
    endgenerate
endmodule
