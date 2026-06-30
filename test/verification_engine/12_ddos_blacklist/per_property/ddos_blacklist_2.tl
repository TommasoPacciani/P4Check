// Generated one-property split of ../ddos_blacklist.tl.

blacklisted_src0_packets_drop: AG(
  (
    {meta.blacklisted_src0 @ ingress.end == 8w1} &&
    {meta.src0_packet @ ingress.end == 8w1}
  ) ->
  {meta.drop @ ingress.end == 8w1}
)
