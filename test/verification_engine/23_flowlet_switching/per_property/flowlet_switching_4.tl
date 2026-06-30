// Generated one-property split of ../flowlet_switching.tl.

new_flowlet_eventually_has_path: AG(
  {meta.new_flowlet_f0 @ ingress.end == 8w1} ->
  AF(
    {meta.path0 @ ingress.end == 8w1} ||
    {meta.path1 @ ingress.end == 8w1}
  )
)
