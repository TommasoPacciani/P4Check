// Case 19: in-band telemetry sampler.
//
// Abstract events:
//   packet_kind == 1: sampled packet
//   packet_kind == 2: normal packet
//
// Digest emission is modeled by the metadata proposition flag
// meta.digest_emitted; no digest extern is used.

#include <core.p4>
#include <v1model.p4>

const bit<8> FLAG_FALSE = 0;
const bit<8> FLAG_TRUE = 1;
const bit<8> PACKET_SAMPLED = 1;
const bit<8> PACKET_NORMAL = 2;
const bit<9> DEFAULT_PORT = 1;

header event_t {
    bit<8> packet_kind;
    bit<8> should_forward;
    bit<8> ingress_timestamp;
}

struct headers {
    event_t event;
}

struct metadata {
    bit<8> sampled_packet;
    bit<8> normal_packet;
    bit<8> forward;
    bit<8> timestamp_written;
    bit<8> digest_emitted;
    bit<8> telemetry_timestamp;
}

parser ParserImpl(packet_in packet,
                  out headers hdr,
                  inout metadata meta,
                  inout standard_metadata_t standard_metadata) {
    state start {
        packet.extract(hdr.event);
        transition accept;
    }
}

control verifyChecksum(inout headers hdr, inout metadata meta) {
    apply { }
}

control ingress(inout headers hdr,
                inout metadata meta,
                inout standard_metadata_t standard_metadata) {
    apply {
        meta.sampled_packet = FLAG_FALSE;
        meta.normal_packet = FLAG_FALSE;
        meta.forward = FLAG_FALSE;
        meta.timestamp_written = FLAG_FALSE;
        meta.digest_emitted = FLAG_FALSE;
        meta.telemetry_timestamp = 0;

        if (hdr.event.packet_kind == PACKET_SAMPLED) {
            meta.sampled_packet = FLAG_TRUE;
        } else if (hdr.event.packet_kind == PACKET_NORMAL) {
            meta.normal_packet = FLAG_TRUE;
        }

        if (hdr.event.should_forward == FLAG_TRUE) {
            meta.forward = FLAG_TRUE;
            standard_metadata.egress_spec = DEFAULT_PORT;
        } else {
            mark_to_drop(standard_metadata);
        }

        if (meta.sampled_packet == FLAG_TRUE) {
            meta.telemetry_timestamp = hdr.event.ingress_timestamp;
            meta.timestamp_written = FLAG_TRUE;
            meta.digest_emitted = FLAG_TRUE;
        }
    }
}

control egress(inout headers hdr,
               inout metadata meta,
               inout standard_metadata_t standard_metadata) {
    apply { }
}

control computeChecksum(inout headers hdr, inout metadata meta) {
    apply { }
}

control DeparserImpl(packet_out packet, in headers hdr) {
    apply {
        packet.emit(hdr.event);
    }
}

V1Switch(
    ParserImpl(),
    verifyChecksum(),
    ingress(),
    egress(),
    computeChecksum(),
    DeparserImpl()
) main;
