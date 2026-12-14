// Config for rrc_boot.sby: H2b, starting at power-on.
bind rrc rrc_env #(.POSTBOOT(0)) u_env (.*);
bind rrc rrc_boot_props u_boot (.*);
