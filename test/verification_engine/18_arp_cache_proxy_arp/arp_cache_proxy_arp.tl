// CTL properties for arp_cache_proxy_arp.p4.

hit_request_eventually_replies: AG(
  (
    {meta.arp_request @ ingress.end == 8w1} &&
    {meta.cache_hit @ ingress.end == 8w1}
  ) ->
  AF({meta.reply_sent @ ingress.end == 8w1})
)

miss_request_eventually_goes_to_controller: AG(
  (
    {meta.arp_request @ ingress.end == 8w1} &&
    {meta.cache_miss @ ingress.end == 8w1}
  ) ->
  AF({meta.controller_sent @ ingress.end == 8w1})
)

learn_event_installs_entry: AG(
  {meta.learn_event @ ingress.end == 8w1} ->
  AX({meta.entry_present @ ingress.end == 8w1})
)

matching_present_request_hits: AG(
  (
    {meta.matching_request @ ingress.end == 8w1} &&
    {meta.entry_present @ ingress.end == 8w1}
  ) ->
  {meta.cache_hit @ ingress.end == 8w1}
)
