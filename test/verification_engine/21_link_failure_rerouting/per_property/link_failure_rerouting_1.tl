// Generated one-property split of ../link_failure_rerouting.tl.

primary_failure_eventually_uses_backup:
  AG(
    (
      {meta.link0_down @ ingress.end == 8w1} &&
      {meta.path0 @ ingress.end == 8w1} &&
      {meta.link1_up @ ingress.end == 8w1}
    ) ->
    AF(
      {meta.path1 @ ingress.end == 8w1} &&
      {meta.rerouted @ ingress.end == 8w1}
    )
  )
