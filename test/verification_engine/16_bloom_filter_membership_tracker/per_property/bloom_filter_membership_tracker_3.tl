// Generated one-property split of ../bloom_filter_membership_tracker.tl.

query_item0_definitely_absent_is_not_maybe_present:
  AG(
    (
      {meta.query_item0 @ ingress.end == 8w1} &&
      {meta.definitely_absent_item0 @ ingress.end == 8w1}
    ) ->
    !({meta.bloom_maybe_present_item0 @ ingress.end == 8w1})
  )
