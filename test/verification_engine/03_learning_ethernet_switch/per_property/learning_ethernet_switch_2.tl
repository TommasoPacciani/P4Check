// Generated one-property split of ../learning_ethernet_switch.tl.

unknown_destination_floods: AG(
  {meta.dst_unknown @ ingress.end == 8w1} ->
  {meta.flood @ ingress.end == 8w1}
)
