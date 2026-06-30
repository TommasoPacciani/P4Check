// Generated one-property split of ../duplicate_packet_suppressor.tl.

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
