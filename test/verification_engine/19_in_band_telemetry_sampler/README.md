# Case 19: In-Band Telemetry Sampler

This fixture models a small in-band telemetry sampler for the verification
engine. The P4 program is a compact P4_16 v1model pipeline with the standard
`ParserImpl`, `verifyChecksum`, `ingress`, `egress`, `computeChecksum`, and
`DeparserImpl` controls.

`in_band_telemetry_sampler.p4` extracts an abstract packet event header. The
`packet_kind` field identifies sampled packets and normal packets, while the
`should_forward` field controls whether the abstract pipeline forwards the
packet. In ingress, the program mirrors these event fields into bit<8>
metadata proposition flags.

For sampled packets, ingress writes an abstract telemetry timestamp into
metadata, raises `meta.timestamp_written`, and models digest emission by
setting `meta.digest_emitted`. No digest extern is used. Normal packets are
forwarded according to the input event but never raise the digest flag.

`in_band_telemetry_sampler.tl` contains four CTL properties:

- `sampled_packet_eventually_reports`: `AG(sampled_packet -> AF(timestamp_written && digest_emitted))`
- `sampled_forward_has_timestamp`: `AG((sampled_packet && forward) -> timestamp_written)`
- `normal_packet_no_digest`: `AG(normal_packet -> !digest_emitted)`
- `digest_only_for_sampled`: `AG(digest_emitted -> sampled_packet)`
