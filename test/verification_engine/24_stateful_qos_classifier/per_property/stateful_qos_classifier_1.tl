// Generated one-property split of ../stateful_qos_classifier.tl.

good_flow_f0_eventually_high_or_normal:
  AG(
    {meta.good_flow_f0 @ ingress.end == 8w1} ->
    AF(
      {meta.priority_high_f0 @ ingress.end == 8w1} ||
      {meta.priority_normal_f0 @ ingress.end == 8w1}
    )
  )
