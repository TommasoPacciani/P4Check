// CTL properties for duplicate_packet_suppressor.p4.

first_seq0_eventually_allowed_and_recorded: AG(
  (
    {meta.seq0_packet @ ingress.end == 8w1} &&
    !({meta.seq0_seen @ ingress.end == 8w1})
  ) ->
  AF(
    {meta.allow @ ingress.end == 8w1} &&
    {meta.record_seq0 @ ingress.end == 8w1}
  )
)

duplicate_seq0_drops: AG(
  (
    {meta.seq0_packet @ ingress.end == 8w1} &&
    {meta.seq0_seen @ ingress.end == 8w1}
  ) ->
  {meta.drop @ ingress.end == 8w1}
)

record_seq0_persists_seen: AG(
  {meta.record_seq0 @ ingress.end == 8w1} ->
  AX({meta.seq0_seen @ ingress.end == 8w1})
)

drop_excludes_allow: AG(
  {meta.drop @ ingress.end == 8w1} ->
  !({meta.allow @ ingress.end == 8w1})
)
