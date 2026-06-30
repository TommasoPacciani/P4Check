// Generated one-property split of ../in_band_telemetry_sampler.tl.

digest_only_for_sampled: AG(
  {meta.digest_emitted @ ingress.end == 8w1} ->
  {meta.sampled_packet @ ingress.end == 8w1}
)
