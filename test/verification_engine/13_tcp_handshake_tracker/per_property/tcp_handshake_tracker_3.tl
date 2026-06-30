// Generated one-property split of ../tcp_handshake_tracker.tl.

ack_from_client_establishes_connection: AG(
  (
    {meta.state_synack_seen @ ingress.end == 8w1} &&
    {meta.ack_from_client @ ingress.end == 8w1}
  ) ->
  AX({meta.state_established @ ingress.end == 8w1})
)
