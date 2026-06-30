// Generated one-property split of ../flowlet_switching.tl.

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
