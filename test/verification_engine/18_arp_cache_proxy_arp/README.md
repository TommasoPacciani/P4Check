# Case 18: ARP Cache / Proxy ARP

This fixture models an abstract proxy ARP cache for the verification engine.
The P4 program is a small P4_16 v1model pipeline with the standard
`ParserImpl`, `verifyChecksum`, `ingress`, `egress`, `computeChecksum`, and
`DeparserImpl` controls.

`arp_cache_proxy_arp.p4` extracts a compact event header with an ARP request
flag, a learning-event flag, a request target IP, and the IP/MAC pair learned
from the controller or control plane. The ingress control maintains one cache
entry in registers. A learn event installs that entry. A request matching the
present entry is treated as a cache hit and answered locally, while a request
that does not match the cache is treated as a miss and sent to the controller.

The metadata exposes bit<8> proposition flags for the temporal formulas:
`arp_request`, `cache_hit`, `cache_miss`, `reply_sent`, `controller_sent`,
`learn_event`, `entry_present`, and `matching_request`.

`arp_cache_proxy_arp.tl` contains four CTL properties:

- `hit_request_eventually_replies`: `AG((arp_request && cache_hit) -> AF(reply_sent))`
- `miss_request_eventually_goes_to_controller`: `AG((arp_request && cache_miss) -> AF(controller_sent))`
- `learn_event_installs_entry`: `AG(learn_event -> AX(entry_present))`
- `matching_present_request_hits`: `AG((matching_request && entry_present) -> cache_hit)`
