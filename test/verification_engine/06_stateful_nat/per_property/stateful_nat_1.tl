// Generated one-property split of ../stateful_nat.tl.

private_to_public_eventually_allocates: AG(
  {meta.private_to_public @ ingress.end == 8w1} ->
  AF({meta.mapping_allocated @ ingress.end == 8w1})
)
