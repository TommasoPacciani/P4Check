// Generated one-property split of ../stateful_nat.tl.

public_reply_miss_drops: AG(
  {if (meta.public_reply @ ingress.end == 8w1 && meta.reverse_mapping_hit @ ingress.end != 8w1) then meta.drop @ ingress.end == 8w1}
)
