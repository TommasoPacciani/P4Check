// Generated one-property split of ../bloom_filter_membership_tracker.tl.

insert_item0_eventually_sets_bits:
  AG(
    {meta.insert_item0 @ ingress.end == 8w1} ->
    AF({meta.bits_item0_set @ ingress.end == 8w1})
  )
