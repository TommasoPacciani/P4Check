# Case 4: MAC Learning With Aging

This fixture models a small MAC-learning dataplane with one abstract table
entry. Packets carry source and destination MAC addresses plus an `idle_tick`
field. The ingress pipeline learns the first observed source address, refreshes
the learned entry when that source appears again, and ages the entry through a
two-step timeout. Once the timeout has been reached, the next packet expires the
entry before it can be refreshed.

Persistent switch state is held in registers:

- `entry_live_reg[0]` records whether the learned MAC entry exists.
- `learned_mac_reg[0]` stores the learned source MAC address.
- `idle_age_reg[0]` stores the current idle age.

The temporal properties observe proposition flags copied into metadata at
`ingress.end`:

- `mac_entry_times_out`: whenever a live entry has reached the idle-timeout
  point, all paths eventually observe `entry_expired`.
- `refresh_preserves_live`: whenever a live entry is refreshed by a packet, all
  immediate next states still have the MAC entry live.
- `expired_entries_are_not_live`: whenever expiration is reported, the MAC entry
  is not live in that same ingress-end state.
