# Case 14: Round-Robin Load Balancer

This fixture models a two-backend load balancer for the verification engine.
The P4 program is a small P4_16 v1model pipeline with the standard
`ParserImpl`, `verifyChecksum`, `ingress`, `egress`, `computeChecksum`, and
`DeparserImpl` controls.

`round_robin_load_balancer.p4` extracts a compact event header containing a
new-flow flag and one up flag for each backend. The ingress control copies
those inputs into bit<8> metadata proposition flags, reads `next_backend[0]`,
and assigns servable new flows to an up backend. When both backends are up,
the selected backend follows the round-robin register and the register is
advanced to the other backend. When only one backend is up, ingress selects
that backend and leaves the next preference pointing at the other backend.

`meta.new_flow` directly reflects the packet's new-flow event. If both
backends are down, the program leaves the flow unassigned rather than selecting
a down backend.

`round_robin_load_balancer.tl` contains four CTL properties:

- `new_flow_eventually_assigned`: `AG(new_flow -> AF(assigned))`
- `assigned_has_no_selection_conflict`: `AG(assigned -> !selection_conflict)`
- `selected_backend_is_up`: `AG((backend0_selected -> backend0_up) && (backend1_selected -> backend1_up))`
- `both_up_new_flow_has_both_next_choices`: `AG((backend0_up && backend1_up && new_flow) -> (EX(backend0_selected) && EX(backend1_selected)))`
