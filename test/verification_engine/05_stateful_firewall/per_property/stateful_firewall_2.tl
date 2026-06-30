// Generated one-property split of ../stateful_firewall.tl.

pending_synack_establishes: AG(({meta.state_syn_sent @ ingress.end == 8w1} &&
  {meta.synack_from_outside @ ingress.end == 8w1}) ->
  AX({meta.state_established @ ingress.end == 8w1}))
