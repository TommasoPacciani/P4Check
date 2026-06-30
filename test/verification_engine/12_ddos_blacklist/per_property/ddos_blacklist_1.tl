// Generated one-property split of ../ddos_blacklist.tl.

attack_signature_eventually_blacklists_src0: AG(
  {meta.attack_signature_src0 @ ingress.end == 8w1} ->
  AF({meta.blacklisted_src0 @ ingress.end == 8w1})
)
