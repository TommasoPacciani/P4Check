// Generated one-property split of ../link_failure_rerouting.tl.

primary_failure_without_backup_drops:
  AG(
    (
      {meta.link0_down @ ingress.end == 8w1} &&
      !({meta.link1_up @ ingress.end == 8w1})
    ) ->
    {meta.drop @ ingress.end == 8w1}
  )
