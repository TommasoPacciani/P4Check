// Case 24: Stateful QoS classifier.
//
// The fixture tracks one abstract flow, f0. Header event fields describe
// whether the current traffic is good, misbehaving, and congested. Metadata
// mirrors proposition flags for CTL formulas at ingress.end, while
// priority_state_f0 stores the persistent QoS class.

#include <core.p4>
#include <v1model.p4>

const bit<8> FALSE = 8w0;
const bit<8> TRUE = 8w1;

const bit<8> FLOW_F0 = 8w0;
const bit<8> PRIORITY_LOW = 8w0;
const bit<8> PRIORITY_NORMAL = 8w1;
const bit<8> PRIORITY_HIGH = 8w2;
const bit<9> FORWARD_PORT = 9w1;

header event_t {
    bit<8> flow_id;
    bit<8> good;
    bit<8> misbehaving;
    bit<8> congestion;
}

struct headers {
    event_t event;
}

struct metadata {
    bit<8> good_flow_f0;
    bit<8> misbehaving_flow_f0;
    bit<8> congestion;
    bit<8> priority_low_f0;
    bit<8> priority_normal_f0;
    bit<8> priority_high_f0;
}

register<bit<8>>(1) priority_state_f0;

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
    bit<8> priority;

    apply {
        priority_state_f0.read(priority, 0);

        meta.good_flow_f0 = FALSE;
        meta.misbehaving_flow_f0 = FALSE;
        meta.congestion = FALSE;
        meta.priority_low_f0 = FALSE;
        meta.priority_normal_f0 = FALSE;
        meta.priority_high_f0 = FALSE;
        standard_metadata.egress_spec = FORWARD_PORT;

        if (hdr.event.congestion == TRUE) {
            meta.congestion = TRUE;
        }

        if (hdr.event.flow_id == FLOW_F0) {
            if (hdr.event.misbehaving == TRUE) {
                meta.misbehaving_flow_f0 = TRUE;
                priority = PRIORITY_LOW;
            } else if (hdr.event.good == TRUE) {
                meta.good_flow_f0 = TRUE;

                if (hdr.event.congestion == TRUE) {
                    priority = PRIORITY_NORMAL;
                } else {
                    priority = PRIORITY_HIGH;
                }
            } else if ((hdr.event.congestion == TRUE) &&
                       (priority == PRIORITY_HIGH)) {
                priority = PRIORITY_NORMAL;
            }
        } else if ((hdr.event.congestion == TRUE) &&
                   (priority == PRIORITY_HIGH)) {
            priority = PRIORITY_NORMAL;
        }

        if (priority == PRIORITY_LOW) {
            meta.priority_low_f0 = TRUE;
        } else if (priority == PRIORITY_HIGH) {
            meta.priority_high_f0 = TRUE;
        } else {
            priority = PRIORITY_NORMAL;
            meta.priority_normal_f0 = TRUE;
        }

        priority_state_f0.write(0, priority);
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
