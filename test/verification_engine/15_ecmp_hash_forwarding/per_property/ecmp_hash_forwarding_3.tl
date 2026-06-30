// Generated one-property split of ../ecmp_hash_forwarding.tl.

stable_flow_f0_hash_path1_selects_path1:
  AG(
    (
      {meta.flow_f0 @ ingress.end == 8w1} &&
      {meta.hash_path1 @ ingress.end == 8w1} &&
      !({meta.route_change @ ingress.end == 8w1})
    ) ->
    {meta.path1 @ ingress.end == 8w1}
  )
