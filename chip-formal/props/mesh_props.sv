// H11: a cut tamper mesh raises the alarm (sec/rtl/mesh.sv). Bound into mesh, the top module.
// The mesh wires themselves are closed (meshlines_2d is a hard macro); the sby script cuts their
// outputs (mlapt) so every tap point can read any value, as a cut or bridged wire would.
// Software drives a pattern (cr_mldrv) and enables checking per line (cr_mlie); here it has done
// so before the check starts, and leaves them unchanged.
module mesh_props #(parameter LC = 64, parameter PC = 32) (
    input bit                    clk,
    input bit                    resetn,
    input bit                    cmsatpg,
    input logic [LC-1:0]         cr_mldrv,
    input logic [LC-1:0]         cr_mlie,
    input logic [LC-1:0][PC-1:0] mlapt,
    input logic                  irq
);
    // Environment: reset in the first cycle, no scan test, the mesh set up and left alone.
    reg [2:0] step = 3'd0;
    always @(posedge clk) if (step != 3'd7) step <= step + 3'd1;
    reg [LC-1:0] drv0, ie0;
    always @(posedge clk) if (step == 3'd1) begin drv0 <= cr_mldrv; ie0 <= cr_mlie; end
    always @* begin
        assume (resetn == (step != 3'd0));
        assume (!cmsatpg);
        if (step >= 3'd2) assume (cr_mldrv == drv0 && cr_mlie == ie0);
    end

    // A tap point on a checked line reads something other than what the line is driven with.
    logic broken;
    always @* begin
        broken = 1'b0;
        for (int i = 0; i < LC; i++)
            for (int j = 0; j < PC; j++)
                if (cr_mlie[i] && mlapt[i][j] != cr_mldrv[i]) broken = 1'b1;
    end

    reg b1 = 1'b0, b2 = 1'b0;
    always @(posedge clk) begin
        b1 <= resetn && step >= 3'd1 && broken;
        b2 <= b1;
    end

    // H11: a broken mesh line raises the alarm two clock edges later.
    always @* if (b2) h11_cut_raises_alarm: assert (irq);
    // H11b: and the alarm does not rise without one.
    always @* if (step >= 3'd3 && irq) h11_no_false_alarm: assert (b2);

    always @(posedge clk) c_alarm: cover (b2 && irq);
endmodule
