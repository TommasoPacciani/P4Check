// CTL properties for stateful_qos_classifier.p4.
//
// This file uses the supported surface syntax: named properties, AG/AF,
// logical !, &&, ||, ->, and braced P4 expressions at ingress.end.

good_flow_f0_eventually_high_or_normal:
  AG(
    {meta.good_flow_f0 @ ingress.end == 8w1} ->
    AF(
      {meta.priority_high_f0 @ ingress.end == 8w1} ||
      {meta.priority_normal_f0 @ ingress.end == 8w1}
    )
  )

misbehaving_flow_f0_eventually_low:
  AG(
    {meta.misbehaving_flow_f0 @ ingress.end == 8w1} ->
    AF({meta.priority_low_f0 @ ingress.end == 8w1})
  )

low_priority_f0_excludes_high:
  AG(
    {meta.priority_low_f0 @ ingress.end == 8w1} ->
    !({meta.priority_high_f0 @ ingress.end == 8w1})
  )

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
