// Stubs for the TRNG check (trng.sv): the analog entropy cells, the random core and the
// DMA channel are left undriven, so their outputs (the health-test error included) are free.
module RNG_CELL (input wire IN_0P1U, input logic [2:0] SEL, input logic EN,
    output logic RNG1_OUT, RNG2_OUT, RNG3_OUT, RNG4_OUT, RNG5_OUT, RNG6_OUT, RNG7_OUT, RNG8_OUT);
endmodule
module OSC_32M (input logic EN, input logic [6:0] CFG, output logic CKO);
endmodule
module RNGCELL_BUF (input wire A, output wire Z);
    assign Z = A;
endmodule
module rng_top #(parameter GENERATE_0=4'd1, GENERATE_1=4'd2, GENERATE_2=4'd4, GENERATE_3=4'd8,
                 RESEED_1=11'd1, RESEED_2=11'd128, RESEED_3=11'd1024, ANA_NUM=4'd8) (
    input wire clk, rstn,
    input wire [ANA_NUM-1:0] clk_ana, ana_en, ana_data, ana_vld,
    input wire partityfilter_en, rngcore_en, rngcore_rddone, trng_drng_sel,
    input wire [1:0] generate_interval, reseed_interval, postprocess_opt,
    input wire additional_input_gen_en,
    input wire [255:0] additional_input_generate, additional_input_reseed, personalization_string,
    input wire buf_read, buf_write, input wire [2:0] buf_addr, input wire [31:0] buf_datain,
    input wire healthtest_en, input wire [5:0] healthtest_length,
    output wire buf_ready, healthtest_err, output wire [31:0] buf_dataout,
    output wire drng_reseed_req, output wire [127:0] rngcore_dataout, output wire rngcore_dataout_vld);
endmodule
module scedma_chnl import scedma_pkg::*; #(parameter TCW = scedma_pkg::TRANSCNTW, parameter DW = 32) (
    input bit clk, resetn, input chnlcfg_t thecfg, input bit start, output bit busy, done,
    output chnlreq_t rpreq, input chnlres_t rpres, output chnlreq_t wpreq, input chnlres_t wpres,
    output bit [7:0] intr);
endmodule
