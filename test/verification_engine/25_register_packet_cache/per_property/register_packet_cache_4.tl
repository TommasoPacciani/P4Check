// Generated one-property split of ../register_packet_cache.tl.

matching_present_lookup_hits: AG(
  (
    {meta.cache_entry_present @ ingress.end == 8w1} &&
    {meta.matching_lookup @ ingress.end == 8w1}
  ) ->
  {meta.cache_hit @ ingress.end == 8w1}
)
