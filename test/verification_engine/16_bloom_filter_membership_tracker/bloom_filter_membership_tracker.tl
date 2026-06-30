// CTL properties for bloom_filter_membership_tracker.p4.

insert_item0_eventually_sets_bits:
  AG(
    {meta.insert_item0 @ ingress.end == 8w1} ->
    AF({meta.bits_item0_set @ ingress.end == 8w1})
  )

query_item0_with_bits_is_maybe_present:
  AG(
    (
      {meta.query_item0 @ ingress.end == 8w1} &&
      {meta.bits_item0_set @ ingress.end == 8w1}
    ) ->
    {meta.bloom_maybe_present_item0 @ ingress.end == 8w1}
  )

query_item0_definitely_absent_is_not_maybe_present:
  AG(
    (
      {meta.query_item0 @ ingress.end == 8w1} &&
      {meta.definitely_absent_item0 @ ingress.end == 8w1}
    ) ->
    !({meta.bloom_maybe_present_item0 @ ingress.end == 8w1})
  )

insert_item0_makes_future_queries_maybe_present:
  AG(
    {meta.insert_item0 @ ingress.end == 8w1} ->
    AG(
      {meta.query_item0 @ ingress.end == 8w1} ->
      {meta.bloom_maybe_present_item0 @ ingress.end == 8w1}
    )
  )
