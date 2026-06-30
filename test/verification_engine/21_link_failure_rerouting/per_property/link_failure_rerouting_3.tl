// Generated one-property split of ../link_failure_rerouting.tl.

forward_avoids_failed_primary:
  AG(
    {meta.forward @ ingress.end == 8w1} ->
    !(
      {meta.path0 @ ingress.end == 8w1} &&
      {meta.link0_down @ ingress.end == 8w1}
    )
  )
