// Generated one-property split of ../stateful_qos_classifier.tl.

misbehaving_flow_f0_eventually_low:
  AG(
    {meta.misbehaving_flow_f0 @ ingress.end == 8w1} ->
    AF({meta.priority_low_f0 @ ingress.end == 8w1})
  )
