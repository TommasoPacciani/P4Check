// CTL properties for register_packet_cache.p4.

hit_lookup_eventually_sends_cached_response: AG(
  (
    {meta.cache_lookup @ ingress.end == 8w1} &&
    {meta.cache_hit @ ingress.end == 8w1}
  ) ->
  AF({meta.cached_response_sent @ ingress.end == 8w1})
)

miss_lookup_eventually_forwards_backend: AG(
  (
    {meta.cache_lookup @ ingress.end == 8w1} &&
    {meta.cache_miss @ ingress.end == 8w1}
  ) ->
  AF({meta.backend_forwarded @ ingress.end == 8w1})
)

insert_event_installs_entry: AG(
  {meta.cache_insert @ ingress.end == 8w1} ->
  AX({meta.cache_entry_present @ ingress.end == 8w1})
)

matching_present_lookup_hits: AG(
  (
    {meta.cache_entry_present @ ingress.end == 8w1} &&
    {meta.matching_lookup @ ingress.end == 8w1}
  ) ->
  {meta.cache_hit @ ingress.end == 8w1}
)
