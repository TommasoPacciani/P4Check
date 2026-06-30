// Generated one-property split of ../ddos_blacklist.tl.

expired_blacklist_eventually_unblacklists_src0: AG(
  (
    {meta.blacklisted_src0 @ ingress.end == 8w1} &&
    {meta.blacklist_ttl_expired @ ingress.end == 8w1}
  ) ->
  AF({meta.unblacklisted_src0 @ ingress.end == 8w1})
)
