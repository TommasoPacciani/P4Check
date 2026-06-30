// Generated one-property split of ../learning_ethernet_switch.tl.

forward_never_to_ingress: AG(
  {meta.forward @ ingress.end == 8w1} ->
  !({meta.out_is_inport @ ingress.end == 8w1})
)
