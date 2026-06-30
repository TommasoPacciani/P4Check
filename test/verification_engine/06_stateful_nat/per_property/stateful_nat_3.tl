// Generated one-property split of ../stateful_nat.tl.

public_reply_hit_eventually_translates_destination: AG(
  (
    {meta.public_reply @ ingress.end == 8w1} &&
    {meta.reverse_mapping_hit @ ingress.end == 8w1}
  ) ->
  AF({meta.translated_dst @ ingress.end == 8w1})
)
