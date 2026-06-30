// Generated one-property split of ../stateful_firewall.tl.

fin_eventually_closes: AG({meta.fin_seen @ ingress.end == 8w1} ->
  AF({meta.state_closed @ ingress.end == 8w1}))
