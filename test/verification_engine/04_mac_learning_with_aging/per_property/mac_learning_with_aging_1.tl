// Generated one-property split of ../mac_learning_with_aging.tl.

mac_entry_times_out: AG(
  (
    {meta.mac_entry_live @ ingress.end == 8w1} &&
    {meta.idle_timeout @ ingress.end == 8w1}
  ) ->
  AF({meta.entry_expired @ ingress.end == 8w1})
)
