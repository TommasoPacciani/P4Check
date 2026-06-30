// Generated one-property split of ../flowlet_switching.tl.

timeout_eventually_opens_new_flowlet: AG(
  {meta.flowlet_timeout_f0 @ ingress.end == 8w1} ->
  AF({meta.new_flowlet_f0 @ ingress.end == 8w1})
)
