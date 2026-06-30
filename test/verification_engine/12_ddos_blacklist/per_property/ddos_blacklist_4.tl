// Generated one-property split of ../ddos_blacklist.tl.

unblacklisted_src0_is_not_blacklisted: AG(
  {meta.unblacklisted_src0 @ ingress.end == 8w1} ->
  !({meta.blacklisted_src0 @ ingress.end == 8w1})
)
