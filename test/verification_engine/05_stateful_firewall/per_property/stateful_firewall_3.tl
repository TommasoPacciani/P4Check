// Generated one-property split of ../stateful_firewall.tl.

inbound_without_established_drops: AG(({meta.inbound_packet @ ingress.end == 8w1} &&
  !({meta.state_established @ ingress.end == 8w1})) ->
  {meta.drop @ ingress.end == 8w1})
