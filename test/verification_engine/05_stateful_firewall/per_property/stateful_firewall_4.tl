// Generated one-property split of ../stateful_firewall.tl.

inbound_established_allows: AG(({meta.inbound_packet @ ingress.end == 8w1} &&
  {meta.state_established @ ingress.end == 8w1}) ->
  {meta.allow @ ingress.end == 8w1})
