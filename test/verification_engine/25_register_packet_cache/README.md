# Case 25: Register Packet Cache

This fixture models an abstract register-backed packet cache for the
verification engine. The P4 program is a compact P4_16 v1model pipeline with
the standard `ParserImpl`, `verifyChecksum`, `ingress`, `egress`,
`computeChecksum`, and `DeparserImpl` controls.

`register_packet_cache.p4` extracts a cache event header with lookup and
insert flags, a lookup key, an insert key, and the response value to install.
The ingress control reads one cache entry from registers before processing the
lookup. A lookup matching the present entry is a cache hit and returns the
stored response locally. A lookup that does not match is a cache miss and is
forwarded to the backend. An insert event writes a new key/response pair into
the registers for later packets, so a miss can model forwarding to the backend
and installing the returned response for future lookups.

The metadata exposes bit<8> proposition flags for the temporal formulas:
`cache_lookup`, `cache_hit`, `cache_miss`, `cached_response_sent`,
`backend_forwarded`, `cache_insert`, `cache_entry_present`, and
`matching_lookup`.

`register_packet_cache.tl` contains four CTL properties:

- `hit_lookup_eventually_sends_cached_response`: `AG((cache_lookup && cache_hit) -> AF(cached_response_sent))`
- `miss_lookup_eventually_forwards_backend`: `AG((cache_lookup && cache_miss) -> AF(backend_forwarded))`
- `insert_event_installs_entry`: `AG(cache_insert -> AX(cache_entry_present))`
- `matching_present_lookup_hits`: `AG((cache_entry_present && matching_lookup) -> cache_hit)`
