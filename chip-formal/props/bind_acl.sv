// Config for rrc_acl.sby: H12, starting right after boot, with the rule table modelled.
bind rrc rrc_env #(.POSTBOOT(1)) u_env (.*, .ahb_hsel(ahbarray.hsel), .ahb_htrans(ahbarray.htrans), .ahb_haddr(ahbarray.haddr));
bind rrc rrc_acl_props u_acl (.*, .hrdata(ahbarray.hrdata), .wa(acram.wa), .word(acram.word));
`ifdef CLEAN_BUS
bind rrc rrc_clean_bus u_bus (.*, .ahb_hwdata(ahbarray.hwdata));
`endif
