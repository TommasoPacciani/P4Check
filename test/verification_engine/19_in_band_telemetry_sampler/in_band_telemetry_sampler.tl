sampled_packet_eventually_reports: AG(
  {meta.sampled_packet @ ingress.end == 8w1} ->
  AF(
    {meta.timestamp_written @ ingress.end == 8w1} &&
    {meta.digest_emitted @ ingress.end == 8w1}
  )
)

sampled_forward_has_timestamp: AG(
  (
    {meta.sampled_packet @ ingress.end == 8w1} &&
    {meta.forward @ ingress.end == 8w1}
  ) ->
  {meta.timestamp_written @ ingress.end == 8w1}
)

normal_packet_no_digest: AG(
  {meta.normal_packet @ ingress.end == 8w1} ->
  !({meta.digest_emitted @ ingress.end == 8w1})
)

digest_only_for_sampled: AG(
  {meta.digest_emitted @ ingress.end == 8w1} ->
  {meta.sampled_packet @ ingress.end == 8w1}
)
