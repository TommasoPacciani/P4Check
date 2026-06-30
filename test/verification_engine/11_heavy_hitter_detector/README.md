# Case 11: Heavy-Hitter Detector

This fixture models a small P4_16 v1model heavy-hitter detector for a single
tracked flow, `f0`. The parser extracts an event header with a flow identifier
and packet byte count. The ingress control maintains three one-entry registers:
packet count, byte count, and a persistent heavy-state flag for `f0`.

For packets from `f0`, ingress increments the packet and byte counters. Once the
packet or byte threshold is reached, it latches the heavy-state register. Every
subsequent `f0` packet is metered; metered packets are either rate-limited or
dropped depending on the accumulated byte count. Non-`f0` packets do not update
the `f0` counters.

The metadata fields are proposition flags for the CTL specifications:

- `flow_f0`: the current packet belongs to `f0`
- `threshold_reached_f0`: the `f0` threshold is reached in the current state
- `marked_heavy_f0`: the persistent heavy mark for `f0` is set
- `drop_f0`: the current `f0` packet is dropped
- `rate_limited_f0`: the current `f0` packet is rate-limited
- `metered_f0`: the current `f0` packet is metered

The properties in `heavy_hitter_detector.tl` check:

- `AG(threshold_reached_f0 -> AF(marked_heavy_f0))`
- `AG((marked_heavy_f0 && flow_f0) -> (drop_f0 || rate_limited_f0))`
- `AG(marked_heavy_f0 -> AG(flow_f0 -> metered_f0))`
- `EF(marked_heavy_f0)`
