new_flow_eventually_assigned: AG(
  {meta.new_flow @ ingress.end == 8w1} ->
  AF({meta.assigned @ ingress.end == 8w1})
)

assigned_has_no_selection_conflict: AG(
  {meta.assigned @ ingress.end == 8w1} ->
  !({meta.selection_conflict @ ingress.end == 8w1})
)

selected_backend_is_up: AG(
  ({meta.backend0_selected @ ingress.end == 8w1} ->
   {meta.backend0_up @ ingress.end == 8w1}) &&
  ({meta.backend1_selected @ ingress.end == 8w1} ->
   {meta.backend1_up @ ingress.end == 8w1})
)

both_up_new_flow_has_both_next_choices: AG(
  (
    {meta.backend0_up @ ingress.end == 8w1} &&
    {meta.backend1_up @ ingress.end == 8w1} &&
    {meta.new_flow @ ingress.end == 8w1}
  ) ->
  (
    EX({meta.backend0_selected @ ingress.end == 8w1}) &&
    EX({meta.backend1_selected @ ingress.end == 8w1})
  )
)
