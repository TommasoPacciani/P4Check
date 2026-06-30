// CTL properties for tcp_handshake_tracker.p4.

syn_from_client_advances_to_syn_sent: AG(
  {meta.syn_from_client @ ingress.end == 8w1} ->
  AX({meta.state_syn_sent @ ingress.end == 8w1})
)

synack_from_server_advances_to_synack_seen: AG(
  (
    {meta.state_syn_sent @ ingress.end == 8w1} &&
    {meta.synack_from_server @ ingress.end == 8w1}
  ) ->
  AX({meta.state_synack_seen @ ingress.end == 8w1})
)

ack_from_client_establishes_connection: AG(
  (
    {meta.state_synack_seen @ ingress.end == 8w1} &&
    {meta.ack_from_client @ ingress.end == 8w1}
  ) ->
  AX({meta.state_established @ ingress.end == 8w1})
)

data_before_established_drops: AG(
  (
    {meta.data_packet @ ingress.end == 8w1} &&
    !({meta.state_established @ ingress.end == 8w1})
  ) ->
  {meta.drop @ ingress.end == 8w1}
)

data_after_established_allows: AG(
  (
    {meta.data_packet @ ingress.end == 8w1} &&
    {meta.state_established @ ingress.end == 8w1}
  ) ->
  {meta.allow @ ingress.end == 8w1}
)
