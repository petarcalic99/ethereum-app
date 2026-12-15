// Config for rrc_key.sby: H3 (and later H4), starting right after boot.
bind rrc rrc_env #(.POSTBOOT(1)) u_env (.*, .ahb_hsel(ahbarray.hsel), .ahb_htrans(ahbarray.htrans), .ahb_haddr(ahbarray.haddr));
bind rrc rrc_key_props u_key (.*, .hrdata(ahbarray.hrdata));
