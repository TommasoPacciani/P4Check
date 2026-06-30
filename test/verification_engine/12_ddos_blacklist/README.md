# Case 12: DDoS Blacklist

This fixture models a small DDoS blacklist dataplane in P4_16 using the v1model
architecture. Packets carry an abstract event header with a source identifier,
an attack-signature flag, and a TTL tick. The ingress pipeline detects attack
signatures from source 0, blacklists that source, drops blacklisted source-0
packets, and ages the blacklist until its TTL expires.

Persistent switch state is held in registers:

- `blacklist_state_reg[0]` records whether source 0 is unblacklisted,
  blacklisted, or pending re-blacklist after an expiry-clearing step.
- `blacklist_ttl_reg[0]` stores the remaining blacklist TTL.

The pending re-blacklist state is used only when an attack-signature packet
arrives on the exact step that clears an expired blacklist. The pipeline first
exposes the unblacklisted observation for the expired TTL, then reinstates the
blacklist on the next packet.

Metadata fields expose `bit<8>` proposition flags for the CTL properties:

- `attack_signature_src0`: the current packet is from source 0 and carries an
  attack signature.
- `src0_packet`: the current packet is from source 0.
- `blacklisted_src0`: source 0 is blacklisted after ingress processing.
- `blacklist_ttl_expired`: the blacklist TTL has just reached the expiry point.
- `unblacklisted_src0`: source 0 has just been removed from the blacklist.
- `drop`: the current packet is dropped.

The accompanying `ddos_blacklist.tl` properties check that attack signatures
eventually blacklist source 0, blacklisted source-0 packets drop in the same
ingress step, expired blacklist entries eventually unblacklist source 0, and an
unblacklisted observation is never also blacklisted.
