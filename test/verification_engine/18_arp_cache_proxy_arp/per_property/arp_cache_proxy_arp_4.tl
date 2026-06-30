// Generated one-property split of ../arp_cache_proxy_arp.tl.

matching_present_request_hits: AG(
  (
    {meta.matching_request @ ingress.end == 8w1} &&
    {meta.entry_present @ ingress.end == 8w1}
  ) ->
  {meta.cache_hit @ ingress.end == 8w1}
)
