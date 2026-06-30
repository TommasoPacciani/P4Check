// Generated one-property split of ../ecmp_hash_forwarding.tl.

selected_paths_are_exclusive:
  AG(
    (
      {meta.path0 @ ingress.end == 8w1} ||
      {meta.path1 @ ingress.end == 8w1}
    ) ->
    !(
      {meta.path0 @ ingress.end == 8w1} &&
      {meta.path1 @ ingress.end == 8w1}
    )
  )
