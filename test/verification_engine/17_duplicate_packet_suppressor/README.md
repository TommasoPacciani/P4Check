# Case 17: Duplicate Packet Suppressor

This fixture models a small P4_16 v1model duplicate suppressor for sequence
number zero. Packets carry one abstract event header with a `seq_no` field. The
ingress control stores whether `seq0` has already been observed in
`seq0_seen_reg[0]`.

The first packet with `seq_no == 8w0` is allowed and records the sequence by
writing the register. Later packets with the same sequence number are treated as
duplicates: ingress sets `drop` and clears `allow`. Packets with other sequence
numbers are allowed and do not update the `seq0` register.

Metadata fields expose `bit<8>` proposition flags for the CTL properties:

- `seq0_packet`: the current packet carries sequence number zero.
- `seq0_seen`: the persistent `seq0` register was set before this packet.
- `record_seq0`: ingress records the first `seq0` occurrence on this packet.
- `allow`: ingress selected the forwarding outcome.
- `drop`: ingress selected the drop outcome.

The `seq0_seen` flag is a pre-state observation. This makes
`AG(record_seq0 -> AX(seq0_seen))` read as: once ingress records `seq0`, the next
packet observes that `seq0` has been seen.

The accompanying `duplicate_packet_suppressor.tl` properties check:

- `AG((seq0_packet && !seq0_seen) -> AF(allow && record_seq0))`
- `AG((seq0_packet && seq0_seen) -> drop)`
- `AG(record_seq0 -> AX(seq0_seen))`
- `AG(drop -> !allow)`
