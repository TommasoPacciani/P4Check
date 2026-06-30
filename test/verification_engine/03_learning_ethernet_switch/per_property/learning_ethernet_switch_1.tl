// Generated one-property split of ../learning_ethernet_switch.tl.

packet_from_h1_eventually_learned: AG(
  {meta.packet_from_h1 @ ingress.end == 8w1} ->
  AF({meta.mac_h1_learned @ ingress.end == 8w1})
)
