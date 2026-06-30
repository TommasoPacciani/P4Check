// Generated one-property split of ../tcp_handshake_tracker.tl.

synack_from_server_advances_to_synack_seen: AG(
  (
    {meta.state_syn_sent @ ingress.end == 8w1} &&
    {meta.synack_from_server @ ingress.end == 8w1}
  ) ->
  AX({meta.state_synack_seen @ ingress.end == 8w1})
)
