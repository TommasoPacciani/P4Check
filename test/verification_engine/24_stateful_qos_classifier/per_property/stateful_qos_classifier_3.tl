// Generated one-property split of ../stateful_qos_classifier.tl.

low_priority_f0_excludes_high:
  AG(
    {meta.priority_low_f0 @ ingress.end == 8w1} ->
    !({meta.priority_high_f0 @ ingress.end == 8w1})
  )
