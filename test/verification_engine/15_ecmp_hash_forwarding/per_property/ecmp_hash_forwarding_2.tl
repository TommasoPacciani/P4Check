// Generated one-property split of ../ecmp_hash_forwarding.tl.

stable_flow_f0_hash_path0_selects_path0:
  AG(
    (
      {meta.flow_f0 @ ingress.end == 8w1} &&
      {meta.hash_path0 @ ingress.end == 8w1} &&
      !({meta.route_change @ ingress.end == 8w1})
    ) ->
    {meta.path0 @ ingress.end == 8w1}
  )
