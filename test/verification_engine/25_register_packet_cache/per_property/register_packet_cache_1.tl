// Generated one-property split of ../register_packet_cache.tl.

hit_lookup_eventually_sends_cached_response: AG(
  (
    {meta.cache_lookup @ ingress.end == 8w1} &&
    {meta.cache_hit @ ingress.end == 8w1}
  ) ->
  AF({meta.cached_response_sent @ ingress.end == 8w1})
)
