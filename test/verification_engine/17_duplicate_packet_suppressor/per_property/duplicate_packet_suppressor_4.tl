// Generated one-property split of ../duplicate_packet_suppressor.tl.

drop_excludes_allow: AG(
  {meta.drop @ ingress.end == 8w1} ->
  !({meta.allow @ ingress.end == 8w1})
)
