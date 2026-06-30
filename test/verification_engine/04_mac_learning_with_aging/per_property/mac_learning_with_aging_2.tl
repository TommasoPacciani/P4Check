// Generated one-property split of ../mac_learning_with_aging.tl.

refresh_preserves_live: AG(
  (
    {meta.mac_entry_live @ ingress.end == 8w1} &&
    {meta.refresh_seen @ ingress.end == 8w1}
  ) ->
  AX({meta.mac_entry_live @ ingress.end == 8w1})
)
