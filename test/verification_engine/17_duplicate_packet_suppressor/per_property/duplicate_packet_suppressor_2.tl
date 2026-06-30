// Generated one-property split of ../duplicate_packet_suppressor.tl.

duplicate_seq0_drops: AG(
  (
    {meta.seq0_packet @ ingress.end == 8w1} &&
    {meta.seq0_seen @ ingress.end == 8w1}
  ) ->
  {meta.drop @ ingress.end == 8w1}
)
