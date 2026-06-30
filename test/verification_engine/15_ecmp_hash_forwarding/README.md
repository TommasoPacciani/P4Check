# Case 15: ECMP Hash-Based Forwarding

This fixture models a small P4_16 v1model ECMP forwarding program. The parser
extracts one abstract header carrying a flow identifier, packet fields used as
hash input, and a route-change flag.

Ingress computes an abstract 8-bit hash by adding the packet's flow id, source
id, destination id, and hash key. The lower half of the hash space selects ECMP
path 0, and the upper half selects ECMP path 1. When the route-change flag is
set, the program still selects exactly one valid next hop, but it may remap the
hash bucket to the other path.

The ingress control exposes `bit<8>` metadata proposition flags at
`ingress.end`:

- `flow_f0`: the current packet belongs to tracked flow `f0`
- `hash_path0`: the computed hash selects path 0 before route-change remapping
- `hash_path1`: the computed hash selects path 1 before route-change remapping
- `route_change`: the current packet observes a route-change event
- `path0`: ingress selected ECMP path 0
- `path1`: ingress selected ECMP path 1
- `valid_nexthop`: the selected next hop is valid
- `forward`: ingress selected a forwarding outcome

The CTL properties in `ecmp_hash_forwarding.tl` state:

- `AG(forward -> valid_nexthop)`
- `AG((flow_f0 && hash_path0 && !route_change) -> path0)`
- `AG((flow_f0 && hash_path1 && !route_change) -> path1)`
- `AG((path0 || path1) -> !(path0 && path1))`
- `AG(flow_f0 -> AF(path0 || path1))`
