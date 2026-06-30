// Generated one-property split of ../bloom_filter_membership_tracker.tl.

insert_item0_makes_future_queries_maybe_present:
  AG(
    {meta.insert_item0 @ ingress.end == 8w1} ->
    AG(
      {meta.query_item0 @ ingress.end == 8w1} ->
      {meta.bloom_maybe_present_item0 @ ingress.end == 8w1}
    )
  )
