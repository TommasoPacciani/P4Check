# ACL Deny Overrides Allow

This fixture models a small ACL in a P4_16 v1model program. The parser extracts
one header with `src_id`, `dst_id`, and `proto` match fields. The ingress control
sets `bit<8>` proposition flags in metadata:

- `allow_match` is set for packets from source `8w10` to destination `8w20`.
- `deny_match` is set for packets to destination `8w20` using protocol `8w6`.
- `drop` records that ingress selected the drop outcome.
- `forward` records that ingress selected the forwarding outcome.

The allow and deny rules intentionally overlap: a packet with `src_id == 8w10`,
`dst_id == 8w20`, and `proto == 8w6` matches both. Ingress checks the deny flag
first, so a deny match overrides an allow match and the packet is dropped.

The CTL properties in `acl_deny_overrides_allow.tl` state:

- every deny match drops;
- an overlapping deny and allow match still drops;
- any forwarded packet has no deny match;
- any allow match without a deny match eventually reaches a forwarding state.
