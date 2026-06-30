// CTL properties for the learning Ethernet switch fixture.

packet_from_h1_eventually_learned: AG(
  {meta.packet_from_h1 @ ingress.end == 8w1} ->
  AF({meta.mac_h1_learned @ ingress.end == 8w1})
)

unknown_destination_floods: AG(
  {meta.dst_unknown @ ingress.end == 8w1} ->
  {meta.flood @ ingress.end == 8w1}
)

known_destination_unicasts: AG(
  {meta.dst_known @ ingress.end == 8w1} ->
  {meta.unicast @ ingress.end == 8w1}
)

forward_never_to_ingress: AG(
  {meta.forward @ ingress.end == 8w1} ->
  !({meta.out_is_inport @ ingress.end == 8w1})
)
