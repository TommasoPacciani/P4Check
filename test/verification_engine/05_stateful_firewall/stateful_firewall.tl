// CTL properties for stateful_firewall.p4.

syn_from_inside_creates_pending: AG({meta.syn_from_inside @ ingress.end == 8w1} ->
  AX({meta.state_syn_sent @ ingress.end == 8w1}))

pending_synack_establishes: AG(({meta.state_syn_sent @ ingress.end == 8w1} &&
  {meta.synack_from_outside @ ingress.end == 8w1}) ->
  AX({meta.state_established @ ingress.end == 8w1}))

inbound_without_established_drops: AG(({meta.inbound_packet @ ingress.end == 8w1} &&
  !({meta.state_established @ ingress.end == 8w1})) ->
  {meta.drop @ ingress.end == 8w1})

inbound_established_allows: AG(({meta.inbound_packet @ ingress.end == 8w1} &&
  {meta.state_established @ ingress.end == 8w1}) ->
  {meta.allow @ ingress.end == 8w1})

fin_eventually_closes: AG({meta.fin_seen @ ingress.end == 8w1} ->
  AF({meta.state_closed @ ingress.end == 8w1}))
