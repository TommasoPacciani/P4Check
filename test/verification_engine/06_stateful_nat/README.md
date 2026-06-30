# Stateful NAT Fixture

This fixture models a small stateful NAT in P4_16 using the v1model
architecture. Packets carry an abstract event header instead of full Ethernet,
IPv4, and TCP/UDP headers so the verification engine can focus on the stateful
NAT behavior.

The ingress control keeps two NAT mapping slots in registers. A
private-to-public event allocates or refreshes the selected slot, stores the
internal address and port, assigns a stable public port, and rewrites the source
address and source port. A public-reply event looks up the reverse mapping by
public destination port; replies with a hit are rewritten to the internal
destination, and replies without a hit are marked as dropped.

Metadata fields expose bit<8> proposition flags for the CTL properties:

- `private_to_public`: the current packet is an outgoing internal flow.
- `mapping_allocated`: the outgoing flow has a NAT slot after ingress.
- `translated_src`: the outgoing packet source address and port were rewritten.
- `public_reply`: the current packet is an incoming public reply.
- `reverse_mapping_hit`: the reply matched an allocated reverse mapping.
- `translated_dst`: the reply destination address and port were rewritten.
- `drop`: an unmatched reply was dropped.
- `mapping_conflict`: two allocated slots use the same public port.

The accompanying `stateful_nat.tl` properties check that outgoing flows
eventually allocate a mapping, allocated outgoing flows eventually translate the
source, reverse hits eventually translate the destination, unmatched public
replies drop in the same ingress step, and allocated mappings do not conflict.
