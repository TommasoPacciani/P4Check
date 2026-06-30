# Case 21: Link-Failure Rerouting

This fixture models a small P4_16 v1model pipeline that detects a failed
primary link and reroutes packets to a backup path. The parser extracts one
abstract event header containing current link-status flags for link 0 and
link 1.

`link_failure_rerouting.p4` uses a one-entry register as the abstract route
state. The route starts on path 0. When ingress observes path 0 while link 0 is
down and link 1 is up, it records a backup reroute, marks the backup path as
valid, and updates the route state to path 1 without raising `forward` while
the failed primary route is still visible. Later packets use path 1 while the
backup remains valid. If link 0 is down and link 1 is not up, ingress marks the
packet for drop instead of forwarding.

The ingress control exposes these `bit<8>` metadata proposition flags at
`ingress.end`:

- `link0_down`: link 0 is currently failed.
- `link1_up`: link 1 is currently available.
- `path0`: ingress observed the primary path as the active route.
- `path1`: ingress selected the backup path.
- `rerouted`: ingress selected the backup after detecting or remembering a
  link-0 failure.
- `valid_backup_path`: the backup path has been validated for reroute.
- `forward`: ingress selected a forwarding outcome.
- `drop`: ingress selected a drop outcome.

`link_failure_rerouting.tl` contains four CTL properties:

- `primary_failure_eventually_uses_backup`: `AG((link0_down && path0 && link1_up) -> AF(path1 && rerouted))`
- `primary_failure_without_backup_drops`: `AG((link0_down && !link1_up) -> drop)`
- `forward_avoids_failed_primary`: `AG(forward -> !(path0 && link0_down))`
- `reroute_requires_valid_backup_path`: `AG(rerouted -> valid_backup_path)`
