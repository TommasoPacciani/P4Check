// Generated one-property split of ../stateful_qos_classifier.tl.

high_priority_f0_with_congestion_eventually_demoted:
  AG(
    (
      {meta.priority_high_f0 @ ingress.end == 8w1} &&
      {meta.congestion @ ingress.end == 8w1}
    ) ->
    AF(
      {meta.priority_normal_f0 @ ingress.end == 8w1} ||
      {meta.priority_low_f0 @ ingress.end == 8w1}
    )
  )
