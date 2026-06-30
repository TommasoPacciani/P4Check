# Case 5: Stateful Firewall

This fixture models a small stateful firewall over an abstract event header. The
program tracks one connection state in a register:

- `0`: closed
- `1`: SYN sent from the inside network
- `2`: established

The packet header carries the abstract event fields `direction`, `syn`, `ack`,
and `fin`. An outbound SYN moves the register from closed to SYN-sent. A
SYN-ACK from the outside network moves a SYN-sent connection to established.
Ordinary inbound packets are allowed only while the connection is established.
Any FIN event closes the connection.

The ingress control exposes bit<8> metadata proposition flags for the CTL
formulae. The `state_*` propositions describe the persistent connection state
read at the start of the packet; therefore, an `AX(state_*)` property observes
the state written by the previous packet on the next packet.

The CTL properties in `stateful_firewall.tl` check:

- outbound SYNs create pending state on the next step;
- outside SYN-ACKs from pending state create established state on the next step;
- ordinary inbound packets before establishment are dropped;
- ordinary inbound packets after establishment are allowed;
- seeing FIN forces eventual closure.
