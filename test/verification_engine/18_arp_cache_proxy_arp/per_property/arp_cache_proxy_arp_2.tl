// Generated one-property split of ../arp_cache_proxy_arp.tl.

miss_request_eventually_goes_to_controller: AG(
  (
    {meta.arp_request @ ingress.end == 8w1} &&
    {meta.cache_miss @ ingress.end == 8w1}
  ) ->
  AF({meta.controller_sent @ ingress.end == 8w1})
)
