// Generated one-property split of ../in_band_telemetry_sampler.tl.

sampled_packet_eventually_reports: AG(
  {meta.sampled_packet @ ingress.end == 8w1} ->
  AF(
    {meta.timestamp_written @ ingress.end == 8w1} &&
    {meta.digest_emitted @ ingress.end == 8w1}
  )
)
