// Generated one-property split of ../ecmp_hash_forwarding.tl.

flow_f0_eventually_selects_ecmp_path:
  AG(
    {meta.flow_f0 @ ingress.end == 8w1} ->
    AF(
      {meta.path0 @ ingress.end == 8w1} ||
      {meta.path1 @ ingress.end == 8w1}
    )
  )
