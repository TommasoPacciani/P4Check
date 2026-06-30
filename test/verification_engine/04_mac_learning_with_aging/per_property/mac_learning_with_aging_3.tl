// Generated one-property split of ../mac_learning_with_aging.tl.

expired_entries_are_not_live: AG(
  {meta.entry_expired @ ingress.end == 8w1} ->
  {meta.mac_entry_live @ ingress.end == 8w0}
)
