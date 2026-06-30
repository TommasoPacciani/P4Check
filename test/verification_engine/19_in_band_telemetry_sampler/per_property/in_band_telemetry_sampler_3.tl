// Generated one-property split of ../in_band_telemetry_sampler.tl.

normal_packet_no_digest: AG(
  {meta.normal_packet @ ingress.end == 8w1} ->
  !({meta.digest_emitted @ ingress.end == 8w1})
)
