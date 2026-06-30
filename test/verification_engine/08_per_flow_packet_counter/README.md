# 08 Per-Flow Packet Counter

This fixture models a small P4_16 v1model per-flow packet counter. The packet
header carries bit<8> event fields for the flow id, whether the packet is
accepted, and whether the counter should be reset.

The program keeps flow f0's counter in `counter_f0_reg[0]`. A reset event for
flow f0 clears the counter. Otherwise, an accepted packet for flow f0 advances
the counter, and packets for other flows leave the flow f0 counter unchanged.
Reset has priority when both event bits are set.

The ingress control exposes bit<8> metadata proposition flags at `ingress.end`:

- `meta.pkt_f0_accepted`
- `meta.counter_f0_increased`, which reports whether the previous packet
  transition increased the persistent counter
- `meta.counter_f0_decreased`, which reports whether the previous packet
  transition decreased the persistent counter
- `meta.counter_f0_nonzero`, which reports whether the counter is nonzero at
  the start of the current packet transition
- `meta.counter_f0_reset`

The CTL properties in `per_flow_packet_counter.tl` cover the intended abstract
counter behavior:

- accepted flow f0 packets lead to an increased counter flag;
- a nonzero flow f0 counter does not decrease unless a reset event occurs;
- reset events clear the nonzero counter flag;
- some path can reach a nonzero flow f0 counter.
