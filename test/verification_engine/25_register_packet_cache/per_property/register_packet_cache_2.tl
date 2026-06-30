// Generated one-property split of ../register_packet_cache.tl.

miss_lookup_eventually_forwards_backend: AG(
  (
    {meta.cache_lookup @ ingress.end == 8w1} &&
    {meta.cache_miss @ ingress.end == 8w1}
  ) ->
  AF({meta.backend_forwarded @ ingress.end == 8w1})
)
