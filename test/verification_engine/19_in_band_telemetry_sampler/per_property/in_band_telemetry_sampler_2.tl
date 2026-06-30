// Generated one-property split of ../in_band_telemetry_sampler.tl.

sampled_forward_has_timestamp: AG(
  (
    {meta.sampled_packet @ ingress.end == 8w1} &&
    {meta.forward @ ingress.end == 8w1}
  ) ->
  {meta.timestamp_written @ ingress.end == 8w1}
)
