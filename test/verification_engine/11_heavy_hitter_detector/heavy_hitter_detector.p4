// Case 11: Heavy-hitter detector.
//
// The program tracks one flow, f0, with packet and byte counters. When either
// threshold is reached, the heavy mark is latched. Heavy f0 packets are then
// metered and either rate-limited or dropped.

#include <core.p4>
#include <v1model.p4>

const bit<8> FLOW_F0 = 8w0;
const bit<8> PACKET_THRESHOLD = 8w3;
const bit<8> BYTE_THRESHOLD = 8w12;
const bit<8> DROP_BYTE_THRESHOLD = 8w16;
const bit<9> FORWARD_PORT = 9w1;

header event_h {
    bit<8> flow_id;
    bit<8> packet_bytes;
}

struct headers {
    event_h event;
}

struct metadata {
    bit<8> flow_f0;
    bit<8> threshold_reached_f0;
    bit<8> marked_heavy_f0;
    bit<8> drop_f0;
    bit<8> rate_limited_f0;
    bit<8> metered_f0;
    bit<8> packet_count_f0;
    bit<8> byte_count_f0;
}

register<bit<8>>(1) packet_count_f0;
register<bit<8>>(1) byte_count_f0;
register<bit<8>>(1) heavy_state_f0;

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
    bit<8> packets;
    bit<8> bytes;
    bit<8> heavy;
    bit<8> next_packets;
    bit<8> next_bytes;

    apply {
        meta.flow_f0 = 8w0;
        meta.threshold_reached_f0 = 8w0;
        meta.marked_heavy_f0 = 8w0;
        meta.drop_f0 = 8w0;
        meta.rate_limited_f0 = 8w0;
        meta.metered_f0 = 8w0;
        meta.packet_count_f0 = 8w0;
        meta.byte_count_f0 = 8w0;

        packet_count_f0.read(packets, 0);
        byte_count_f0.read(bytes, 0);
        heavy_state_f0.read(heavy, 0);

        next_packets = packets;
        next_bytes = bytes;

        if (hdr.event.flow_id == FLOW_F0) {
            meta.flow_f0 = 8w1;

            if (packets < 8w255) {
                next_packets = packets + 8w1;
            }

            if (bytes <= 8w255 - hdr.event.packet_bytes) {
                next_bytes = bytes + hdr.event.packet_bytes;
            } else {
                next_bytes = 8w255;
            }

            packet_count_f0.write(0, next_packets);
            byte_count_f0.write(0, next_bytes);

            if (heavy == 8w1 ||
                next_packets >= PACKET_THRESHOLD ||
                next_bytes >= BYTE_THRESHOLD) {
                meta.threshold_reached_f0 = 8w1;
                heavy = 8w1;
                heavy_state_f0.write(0, heavy);
            }
        } else if (heavy == 8w1) {
            meta.threshold_reached_f0 = 8w1;
        }

        meta.packet_count_f0 = next_packets;
        meta.byte_count_f0 = next_bytes;
        meta.marked_heavy_f0 = heavy;

        if (meta.flow_f0 == 8w1 && meta.marked_heavy_f0 == 8w1) {
            meta.metered_f0 = 8w1;

            if (next_bytes >= DROP_BYTE_THRESHOLD) {
                meta.drop_f0 = 8w1;
                mark_to_drop(standard_metadata);
            } else {
                meta.rate_limited_f0 = 8w1;
                standard_metadata.egress_spec = FORWARD_PORT;
            }
        } else {
            standard_metadata.egress_spec = FORWARD_PORT;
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
