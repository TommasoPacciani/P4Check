// Generated one-property split of ../learning_ethernet_switch.tl.

known_destination_unicasts: AG(
  {meta.dst_known @ ingress.end == 8w1} ->
  {meta.unicast @ ingress.end == 8w1}
)
