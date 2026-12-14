// Config for rrc_counter.sby: H1 and H2a, starting right after boot.
bind rrc rrc_env #(.POSTBOOT(1)) u_env (.*);
bind rrc rrc_counter_props u_counter (.*);
