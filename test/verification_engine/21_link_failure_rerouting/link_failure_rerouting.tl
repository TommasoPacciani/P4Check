// CTL properties for link_failure_rerouting.p4.

primary_failure_eventually_uses_backup:
  AG(
    (
      {meta.link0_down @ ingress.end == 8w1} &&
      {meta.path0 @ ingress.end == 8w1} &&
      {meta.link1_up @ ingress.end == 8w1}
    ) ->
    AF(
      {meta.path1 @ ingress.end == 8w1} &&
      {meta.rerouted @ ingress.end == 8w1}
    )
  )

primary_failure_without_backup_drops:
  AG(
    (
      {meta.link0_down @ ingress.end == 8w1} &&
      !({meta.link1_up @ ingress.end == 8w1})
    ) ->
    {meta.drop @ ingress.end == 8w1}
  )

forward_avoids_failed_primary:
  AG(
    {meta.forward @ ingress.end == 8w1} ->
    !(
      {meta.path0 @ ingress.end == 8w1} &&
      {meta.link0_down @ ingress.end == 8w1}
    )
  )

reroute_requires_valid_backup_path:
  AG(
    {meta.rerouted @ ingress.end == 8w1} ->
    {meta.valid_backup_path @ ingress.end == 8w1}
  )
