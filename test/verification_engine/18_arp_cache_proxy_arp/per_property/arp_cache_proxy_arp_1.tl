// Generated one-property split of ../arp_cache_proxy_arp.tl.

hit_request_eventually_replies: AG(
  (
    {meta.arp_request @ ingress.end == 8w1} &&
    {meta.cache_hit @ ingress.end == 8w1}
  ) ->
  AF({meta.reply_sent @ ingress.end == 8w1})
)
