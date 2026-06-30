// CTL properties for stateful_ids_pattern_matcher.p4.

stage1_seen_advances_to_ids_state_1: AG(
  {meta.pattern_stage1_seen @ ingress.end == 8w1} ->
  AX({meta.ids_state_1 @ ingress.end == 8w1})
)

stage2_seen_advances_to_ids_state_2: AG(
  (
    {meta.ids_state_1 @ ingress.end == 8w1} &&
    {meta.pattern_stage2_seen @ ingress.end == 8w1}
  ) ->
  AX({meta.ids_state_2 @ ingress.end == 8w1})
)

stage3_seen_marks_malicious_flow: AG(
  (
    {meta.ids_state_2 @ ingress.end == 8w1} &&
    {meta.pattern_stage3_seen @ ingress.end == 8w1}
  ) ->
  AX({meta.malicious_flow @ ingress.end == 8w1})
)

malicious_f0_drops: AG(
  (
    {meta.malicious_flow @ ingress.end == 8w1} &&
    {meta.flow_f0 @ ingress.end == 8w1}
  ) ->
  {meta.drop @ ingress.end == 8w1}
)

malicious_flow_reachable: EF(
  {meta.malicious_flow @ ingress.end == 8w1}
)
