// Generated one-property split of ../bloom_filter_membership_tracker.tl.

query_item0_with_bits_is_maybe_present:
  AG(
    (
      {meta.query_item0 @ ingress.end == 8w1} &&
      {meta.bits_item0_set @ ingress.end == 8w1}
    ) ->
    {meta.bloom_maybe_present_item0 @ ingress.end == 8w1}
  )
