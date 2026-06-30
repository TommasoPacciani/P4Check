// CTL properties for ecmp_hash_forwarding.p4.

forward_has_valid_nexthop:
  AG(
    {meta.forward @ ingress.end == 8w1} ->
    {meta.valid_nexthop @ ingress.end == 8w1}
  )

stable_flow_f0_hash_path0_selects_path0:
  AG(
    (
      {meta.flow_f0 @ ingress.end == 8w1} &&
      {meta.hash_path0 @ ingress.end == 8w1} &&
      !({meta.route_change @ ingress.end == 8w1})
    ) ->
    {meta.path0 @ ingress.end == 8w1}
  )

stable_flow_f0_hash_path1_selects_path1:
  AG(
    (
      {meta.flow_f0 @ ingress.end == 8w1} &&
      {meta.hash_path1 @ ingress.end == 8w1} &&
      !({meta.route_change @ ingress.end == 8w1})
    ) ->
    {meta.path1 @ ingress.end == 8w1}
  )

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

flow_f0_eventually_selects_ecmp_path:
  AG(
    {meta.flow_f0 @ ingress.end == 8w1} ->
    AF(
      {meta.path0 @ ingress.end == 8w1} ||
      {meta.path1 @ ingress.end == 8w1}
    )
  )
