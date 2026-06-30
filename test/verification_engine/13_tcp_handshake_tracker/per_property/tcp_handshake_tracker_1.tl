// Generated one-property split of ../tcp_handshake_tracker.tl.

syn_from_client_advances_to_syn_sent: AG(
  {meta.syn_from_client @ ingress.end == 8w1} ->
  AX({meta.state_syn_sent @ ingress.end == 8w1})
)
