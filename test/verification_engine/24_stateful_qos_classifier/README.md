# Case 24: Stateful QoS Classifier

This fixture models a small P4_16 v1model QoS classifier for one tracked flow,
`f0`. Packets carry an abstract event header with a flow identifier plus
`good`, `misbehaving`, and `congestion` flags. The ingress control keeps the
persistent `f0` service class in `priority_state_f0[0]`, where `0` is low,
`1` is normal, and `2` is high priority.

For `f0`, misbehaving traffic is always demoted to low priority. Good traffic is
promoted to high priority when there is no congestion and to normal priority
when congestion is present. If congestion is observed while the stored `f0`
priority is high, ingress demotes the state to normal before exposing the
priority proposition flags. Non-`f0` packets do not mark the `f0` packet-event
flags, but congestion can still downgrade the stored `f0` priority.

The metadata fields are `bit<8>` proposition flags for the CTL specifications:

- `good_flow_f0`: the current event is non-misbehaving good traffic for `f0`
- `misbehaving_flow_f0`: the current event is misbehaving traffic for `f0`
- `congestion`: the current event reports congestion
- `priority_low_f0`: the stored `f0` priority is low after ingress processing
- `priority_normal_f0`: the stored `f0` priority is normal after ingress processing
- `priority_high_f0`: the stored `f0` priority is high after ingress processing

The properties in `stateful_qos_classifier.tl` check:

- `AG(good_flow_f0 -> AF(priority_high_f0 || priority_normal_f0))`
- `AG(misbehaving_flow_f0 -> AF(priority_low_f0))`
- `AG(priority_low_f0 -> !priority_high_f0)`
- `AG((priority_high_f0 && congestion) -> AF(priority_normal_f0 || priority_low_f0))`
