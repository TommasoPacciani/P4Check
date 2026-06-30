// Generated one-property split of ../stateful_firewall.tl.

syn_from_inside_creates_pending: AG({meta.syn_from_inside @ ingress.end == 8w1} ->
  AX({meta.state_syn_sent @ ingress.end == 8w1}))
