// Config for rrc_boot.sby: H2b, starting at power-on.
bind rrc rrc_env #(.POSTBOOT(0)) u_env (.*, .ahb_hsel(ahbarray.hsel), .ahb_htrans(ahbarray.htrans), .ahb_haddr(ahbarray.haddr));
bind rrc rrc_boot_props u_boot (.*);
