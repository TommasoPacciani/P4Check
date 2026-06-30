// CTL properties for per_flow_packet_counter.p4.
//
// This file uses only supported CTL syntax: named properties, AG/AX/EF,
// logical !, &&, ->, and braced P4 expressions at ingress.end.

pkt_f0_accepted_increases: AG(
  {meta.pkt_f0_accepted @ ingress.end == 8w1} ->
  AX({meta.counter_f0_increased @ ingress.end == 8w1})
)

counter_f0_nonreset_nonzero_never_decreases: AG(
  (
    {meta.counter_f0_nonzero @ ingress.end == 8w1} &&
    !({meta.counter_f0_reset @ ingress.end == 8w1})
  ) ->
  AX(!({meta.counter_f0_decreased @ ingress.end == 8w1}))
)

counter_f0_reset_clears: AG(
  {meta.counter_f0_reset @ ingress.end == 8w1} ->
  AX(!({meta.counter_f0_nonzero @ ingress.end == 8w1}))
)

counter_f0_eventually_nonzero: EF(
  {meta.counter_f0_nonzero @ ingress.end == 8w1}
)
