// Generated one-property split of ../duplicate_packet_suppressor.tl.

record_seq0_persists_seen: AG(
  {meta.record_seq0 @ ingress.end == 8w1} ->
  AX({meta.seq0_seen @ ingress.end == 8w1})
)
