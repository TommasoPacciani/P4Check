// Generated one-property split of ../tcp_handshake_tracker.tl.

data_before_established_drops: AG(
  (
    {meta.data_packet @ ingress.end == 8w1} &&
    !({meta.state_established @ ingress.end == 8w1})
  ) ->
  {meta.drop @ ingress.end == 8w1}
)
