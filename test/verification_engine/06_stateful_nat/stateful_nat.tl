// CTL properties for stateful_nat.p4.

private_to_public_eventually_allocates: AG(
  {meta.private_to_public @ ingress.end == 8w1} ->
  AF({meta.mapping_allocated @ ingress.end == 8w1})
)

allocated_private_flow_eventually_translates_source: AG(
  (
    {meta.private_to_public @ ingress.end == 8w1} &&
    {meta.mapping_allocated @ ingress.end == 8w1}
  ) ->
  AF({meta.translated_src @ ingress.end == 8w1})
)

public_reply_hit_eventually_translates_destination: AG(
  (
    {meta.public_reply @ ingress.end == 8w1} &&
    {meta.reverse_mapping_hit @ ingress.end == 8w1}
  ) ->
  AF({meta.translated_dst @ ingress.end == 8w1})
)

public_reply_miss_drops: AG(
  {if (meta.public_reply @ ingress.end == 8w1 && meta.reverse_mapping_hit @ ingress.end != 8w1) then meta.drop @ ingress.end == 8w1}
)

allocated_mapping_has_no_conflict: AG(
  {if (meta.mapping_allocated @ ingress.end == 8w1) then meta.mapping_conflict @ ingress.end != 8w1}
)
