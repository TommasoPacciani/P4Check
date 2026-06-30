// CTL properties for heavy_hitter_detector.p4.

threshold_reached_eventually_marked:
  AG(
    {meta.threshold_reached_f0 @ ingress.end == 8w1} ->
    AF({meta.marked_heavy_f0 @ ingress.end == 8w1})
  )

marked_flow_is_limited:
  AG(
    (
      {meta.marked_heavy_f0 @ ingress.end == 8w1} &&
      {meta.flow_f0 @ ingress.end == 8w1}
    ) ->
    (
      {meta.drop_f0 @ ingress.end == 8w1} ||
      {meta.rate_limited_f0 @ ingress.end == 8w1}
    )
  )

marked_flow_future_metered:
  AG(
    {meta.marked_heavy_f0 @ ingress.end == 8w1} ->
    AG(
      {meta.flow_f0 @ ingress.end == 8w1} ->
      {meta.metered_f0 @ ingress.end == 8w1}
    )
  )

can_mark_heavy:
  EF({meta.marked_heavy_f0 @ ingress.end == 8w1})
