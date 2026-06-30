// Generated one-property split of ../arp_cache_proxy_arp.tl.

learn_event_installs_entry: AG(
  {meta.learn_event @ ingress.end == 8w1} ->
  AX({meta.entry_present @ ingress.end == 8w1})
)
