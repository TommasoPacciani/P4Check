// Generated one-property split of ../stateful_nat.tl.

allocated_private_flow_eventually_translates_source: AG(
  (
    {meta.private_to_public @ ingress.end == 8w1} &&
    {meta.mapping_allocated @ ingress.end == 8w1}
  ) ->
  AF({meta.translated_src @ ingress.end == 8w1})
)
