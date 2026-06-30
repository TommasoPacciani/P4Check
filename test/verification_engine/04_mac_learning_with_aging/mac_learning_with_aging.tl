// CTL properties for mac_learning_with_aging.p4.

mac_entry_times_out: AG(
  (
    {meta.mac_entry_live @ ingress.end == 8w1} &&
    {meta.idle_timeout @ ingress.end == 8w1}
  ) ->
  AF({meta.entry_expired @ ingress.end == 8w1})
)

refresh_preserves_live: AG(
  (
    {meta.mac_entry_live @ ingress.end == 8w1} &&
    {meta.refresh_seen @ ingress.end == 8w1}
  ) ->
  AX({meta.mac_entry_live @ ingress.end == 8w1})
)

expired_entries_are_not_live: AG(
  {meta.entry_expired @ ingress.end == 8w1} ->
  {meta.mac_entry_live @ ingress.end == 8w0}
)
