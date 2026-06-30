# Case 23: Flowlet Switching

This fixture models a two-path flowlet switch for the verification engine. The
P4 program is a small P4_16 v1model pipeline with the standard `ParserImpl`,
`verifyChecksum`, `ingress`, `egress`, `computeChecksum`, and `DeparserImpl`
controls.

`flowlet_switching.p4` extracts an abstract event header containing a flow id,
an idle-timeout flag, and a path choice for a newly opened flowlet. The ingress
control tracks flow f0 with singleton registers for the active-flowlet bit and
the selected path. Packets in an active f0 flowlet keep the stored path. A f0
packet that carries an idle timeout closes the previous flowlet and opens a new
one, allowing the event's path choice to select either path.

The metadata flags expose the CTL propositions at `ingress.end`:

- `meta.flowlet_active_f0`: flow f0 currently has an active flowlet.
- `meta.path0` and `meta.path1`: the active f0 flowlet is on path 0 or path 1.
- `meta.flowlet_timeout_f0`: the current f0 event timed out the old flowlet.
- `meta.new_flowlet_f0`: the current f0 event opened a new flowlet.

`flowlet_switching.tl` contains four CTL properties:

- `path0_sticks_until_timeout`: `AG((flowlet_active_f0 && path0) -> AX(path0 || flowlet_timeout_f0))`
- `path1_sticks_until_timeout`: `AG((flowlet_active_f0 && path1) -> AX(path1 || flowlet_timeout_f0))`
- `timeout_eventually_opens_new_flowlet`: `AG(flowlet_timeout_f0 -> AF(new_flowlet_f0))`
- `new_flowlet_eventually_has_path`: `AG(new_flowlet_f0 -> AF(path0 || path1))`
