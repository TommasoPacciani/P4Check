# Case 3: Learning Ethernet Switch

This fixture models a small abstract learning Ethernet switch for the
verification engine. The packet carries an event header with source MAC,
destination MAC, and ingress port fields. The ingress control learns modeled
source MAC addresses into persistent top-level registers and records the
learned port for each host.

Forwarding is intentionally abstract. If the destination MAC has not been
learned, the program marks the packet for flood through a multicast group that
excludes the ingress port. If the destination MAC has been learned, the program
selects the learned unicast output. A same-port learned destination is filtered
instead of forwarded, so any packet that is actually forwarded is not sent back
to its ingress port.

The `.tl` file encodes these CTL properties:

- `packet_from_h1_eventually_learned`: `AG(packet_from_h1 -> AF(mac_h1_learned))`.
  Any packet whose source is H1 leads to a state where H1's MAC is learned.
- `unknown_destination_floods`: `AG(dst_unknown -> flood)`. Any packet whose
  destination is not learned is marked for flooding.
- `known_destination_unicasts`: `AG(dst_known -> unicast)`. Any packet whose
  destination is learned selects the unicast forwarding path.
- `forward_never_to_ingress`: `AG(forward -> !out_is_inport)`. Any packet that
  is forwarded is not forwarded back to the ingress port.
