// Generated one-property split of ../tcp_handshake_tracker.tl.

data_after_established_allows: AG(
  (
    {meta.data_packet @ ingress.end == 8w1} &&
    {meta.state_established @ ingress.end == 8w1}
  ) ->
  {meta.allow @ ingress.end == 8w1}
)
