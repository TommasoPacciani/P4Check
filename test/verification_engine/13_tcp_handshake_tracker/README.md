# Case 13: TCP Handshake Tracker

This fixture models a small TCP handshake tracker in a P4_16 v1model program.
Packets carry one abstract event header with a `direction` field and a `flags`
field rather than full Ethernet, IPv4, and TCP headers.

The ingress control stores the handshake phase in `handshake_state_reg[0]`:

- `8w0`: no handshake has been observed.
- `8w1`: a client SYN has been observed.
- `8w2`: a server SYN-ACK has been observed after the SYN.
- `8w3`: the client ACK has completed the handshake.

Metadata fields expose `bit<8>` proposition flags for the CTL properties:

- `syn_from_client`: the current packet is a client SYN.
- `synack_from_server`: the current packet is a server SYN-ACK.
- `ack_from_client`: the current packet is a client ACK.
- `data_packet`: the current packet carries data.
- `state_syn_sent`: the persistent state before the current packet is SYN sent.
- `state_synack_seen`: the persistent state before the current packet is
  SYN-ACK seen.
- `state_established`: the persistent state before the current packet is
  established.
- `drop`: ingress selected the drop outcome.
- `allow`: ingress selected the forwarding outcome.

The state flags are pre-state observations. This makes the `AX` properties read
as next-packet observations after the current packet updates the register.

The accompanying `tcp_handshake_tracker.tl` properties check that a client SYN
advances the next observed state to SYN sent, a server SYN-ACK advances from
SYN sent to SYN-ACK seen, a client ACK advances from SYN-ACK seen to
established, pre-establishment data drops in the same ingress step, and
established data is allowed in the same ingress step.
