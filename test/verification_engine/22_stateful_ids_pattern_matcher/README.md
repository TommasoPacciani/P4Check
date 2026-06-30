# Case 22: Stateful IDS Pattern Matcher

This fixture models a small P4_16 v1model stateful IDS pattern matcher for a
single tracked flow, `f0`. Packets carry an abstract event header with a flow
identifier and a pattern feature field. The ingress pipeline stores one
persistent IDS state in `ids_state_reg[0]`.

The state register uses these values:

- `8w0`: no relevant pattern prefix has been observed.
- `8w1`: the stage-1 feature has been observed.
- `8w2`: the stage-2 feature has been observed after stage 1.
- `8w3`: the stage-3 feature has completed the malicious pattern.

Metadata fields expose `bit<8>` proposition flags for the CTL properties:

- `flow_f0`: the current packet belongs to the tracked flow.
- `pattern_stage1_seen`: the current `f0` packet starts or restarts the
  non-malicious pattern sequence with stage 1.
- `pattern_stage2_seen`: the current `f0` packet carries the stage-2 feature.
- `pattern_stage3_seen`: the current `f0` packet carries the stage-3 feature.
- `ids_state_1`: the persistent IDS pre-state is stage 1.
- `ids_state_2`: the persistent IDS pre-state is stage 2.
- `malicious_flow`: the persistent IDS pre-state is malicious.
- `drop`: ingress selected the drop outcome for the current packet.

The state flags are pre-state observations. Therefore the `AX` properties read
as next-packet observations after the current packet updates the register.
Once the stage-1, stage-2, and stage-3 sequence has been observed for `f0`, the
malicious state is latched. Future `f0` packets in the malicious state are
dropped.

The accompanying `stateful_ids_pattern_matcher.tl` properties check:

- `AG(pattern_stage1_seen -> AX(ids_state_1))`
- `AG((ids_state_1 && pattern_stage2_seen) -> AX(ids_state_2))`
- `AG((ids_state_2 && pattern_stage3_seen) -> AX(malicious_flow))`
- `AG((malicious_flow && flow_f0) -> drop)`
- `EF(malicious_flow)`
