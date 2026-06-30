// Generated one-property split of ../ecmp_hash_forwarding.tl.

forward_has_valid_nexthop:
  AG(
    {meta.forward @ ingress.end == 8w1} ->
    {meta.valid_nexthop @ ingress.end == 8w1}
  )
