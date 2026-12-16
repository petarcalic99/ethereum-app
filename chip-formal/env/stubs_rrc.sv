// Spike stubs for closed/missing macros referenced by rrc.sv (outputs left undriven => free in formal)
`define sram_sp_uhde_inst_acram .trm(16'h0)
`define TRC_WRITE_STATUS
`ifndef ACRAM_MODEL   // rrc_acl.sby and rrc_data.sby model it instead (env/acram_model.sv)
module acram2kx64 (output logic [63:0] q, input logic clk, cen, gwen, input logic [10:0] a, input logic [63:0] d, input logic [15:0] trm);
endmodule
`endif
module trbcx1r32_daric_wrapper (
  input bist_enable, bist_rst_n, jtag_trst_n, clk, bist_clk, tck, inv_tck, tms, tdi, output tdo, input scan_test,
  input rst_n, input [3:0] ip_user_cmd_i, input ip_user_info_i, ip_user_ifren1_i, ip_user_reden_i,
  input [11:0] ip_user_xadr_i, input [4:0] ip_user_yadr_i, input [127:0] ip_user_udin_i, input [17:0] ip_user_tdin_i,
  input ip_user_nap_i, ip_user_pd_i, input [63:0] ip_user_trc_data_i,
  output [145:0] trc_dout_o, output trc_dout_ready_o, output [2:0] ecc_err_o, output [63:0] trc_regif_dout_o,
  output trc_busy_o, trc_err_o,
  input trc_write_suspend_i, trc_write_resume_i, trc_write_abort_i, output trc_write_suspend_o,
  output [63:0] trc_set_failure_status, trc_reset_failure_status, trc_fourth_read_failure_status,
  output sw_r_cfg_status,
  output rrc_pkg::rri_t rri, input rrc_pkg::rro_t rro,
  output [4:0] ifr_index, input ifr_read_dis_test, ifr_write_dis_test,
  input boot0_write_dis_test, boot0_read_dis_test, boot1_write_dis_test, boot1_read_dis_test,
  input fw0_write_dis_test, fw0_read_dis_test, fw1_write_dis_test, fw1_read_dis_test,
  input [39:0] rrsub_size_test);
endmodule
// Arm CM7AAB AXI->AHB bridge is closed; stub leaves the AHB master side undriven (free bus master in formal)
// hwdata is declared 'bit' in ahbif, so left undriven it would stay 0: drive it from a free signal.
module axi_ahb_bdg #(parameter AW = 32, parameter DW = 64) (input logic clk, input logic resetn, axiif.slave axislave, ahbif.master ahbmaster);
    logic [DW-1:0] free_hwdata;
    assign ahbmaster.hwdata = free_hwdata;
endmodule
