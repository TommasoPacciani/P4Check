// Case 23: flowlet switching properties.

path0_sticks_until_timeout: AG(
  (
    {meta.flowlet_active_f0 @ ingress.end == 8w1} &&
    {meta.path0 @ ingress.end == 8w1}
  ) ->
  AX(
    {meta.path0 @ ingress.end == 8w1} ||
    {meta.flowlet_timeout_f0 @ ingress.end == 8w1}
  )
)

path1_sticks_until_timeout: AG(
  (
    {meta.flowlet_active_f0 @ ingress.end == 8w1} &&
    {meta.path1 @ ingress.end == 8w1}
  ) ->
  AX(
    {meta.path1 @ ingress.end == 8w1} ||
    {meta.flowlet_timeout_f0 @ ingress.end == 8w1}
  )
)

timeout_eventually_opens_new_flowlet: AG(
  {meta.flowlet_timeout_f0 @ ingress.end == 8w1} ->
  AF({meta.new_flowlet_f0 @ ingress.end == 8w1})
)

new_flowlet_eventually_has_path: AG(
  {meta.new_flowlet_f0 @ ingress.end == 8w1} ->
  AF(
    {meta.path0 @ ingress.end == 8w1} ||
    {meta.path1 @ ingress.end == 8w1}
  )
)
