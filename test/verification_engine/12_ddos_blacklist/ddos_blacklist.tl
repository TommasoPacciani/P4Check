// CTL properties for ddos_blacklist.p4.

attack_signature_eventually_blacklists_src0: AG(
  {meta.attack_signature_src0 @ ingress.end == 8w1} ->
  AF({meta.blacklisted_src0 @ ingress.end == 8w1})
)

blacklisted_src0_packets_drop: AG(
  (
    {meta.blacklisted_src0 @ ingress.end == 8w1} &&
    {meta.src0_packet @ ingress.end == 8w1}
  ) ->
  {meta.drop @ ingress.end == 8w1}
)

expired_blacklist_eventually_unblacklists_src0: AG(
  (
    {meta.blacklisted_src0 @ ingress.end == 8w1} &&
    {meta.blacklist_ttl_expired @ ingress.end == 8w1}
  ) ->
  AF({meta.unblacklisted_src0 @ ingress.end == 8w1})
)

unblacklisted_src0_is_not_blacklisted: AG(
  {meta.unblacklisted_src0 @ ingress.end == 8w1} ->
  !({meta.blacklisted_src0 @ ingress.end == 8w1})
)
