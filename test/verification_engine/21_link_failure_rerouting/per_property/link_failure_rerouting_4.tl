// Generated one-property split of ../link_failure_rerouting.tl.

reroute_requires_valid_backup_path:
  AG(
    {meta.rerouted @ ingress.end == 8w1} ->
    {meta.valid_backup_path @ ingress.end == 8w1}
  )
