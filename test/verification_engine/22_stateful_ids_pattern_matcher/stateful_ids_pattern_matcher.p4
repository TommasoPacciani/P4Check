// Case 22: Stateful IDS pattern matcher.
//
// The packet header is an abstract IDS event record. A singleton register holds
// the matched pattern prefix for flow f0, while metadata exposes proposition
// flags for CTL formulas at ingress.end.

#include <core.p4>
#include <v1model.p4>

const bit<8> FALSE = 8w0;
const bit<8> TRUE = 8w1;

const bit<8> FLOW_F0 = 8w0;

const bit<8> FEATURE_NONE = 8w0;
const bit<8> FEATURE_STAGE1 = 8w1;
const bit<8> FEATURE_STAGE2 = 8w2;
const bit<8> FEATURE_STAGE3 = 8w3;

const bit<8> STATE_NONE = 8w0;
const bit<8> STATE_IDS_1 = 8w1;
const bit<8> STATE_IDS_2 = 8w2;
const bit<8> STATE_MALICIOUS = 8w3;

const bit<9> FORWARD_PORT = 9w1;
const bit<9> DROP_PORT = 9w511;

header ids_event_t {
    bit<8> flow_id;
    bit<8> pattern_feature;
}

struct headers {
    ids_event_t event;
}

struct metadata {
    bit<8> flow_f0;
    bit<8> pattern_stage1_seen;
    bit<8> pattern_stage2_seen;
    bit<8> pattern_stage3_seen;
    bit<8> ids_state_1;
    bit<8> ids_state_2;
    bit<8> malicious_flow;
    bit<8> drop;
}

register<bit<8>>(1) ids_state_reg;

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
    bit<8> state;
    bit<8> next_state;

    apply {
        ids_state_reg.read(state, 0);
        next_state = state;

        meta.flow_f0 = FALSE;
        meta.pattern_stage1_seen = FALSE;
        meta.pattern_stage2_seen = FALSE;
        meta.pattern_stage3_seen = FALSE;
        meta.ids_state_1 = FALSE;
        meta.ids_state_2 = FALSE;
        meta.malicious_flow = FALSE;
        meta.drop = FALSE;
        standard_metadata.egress_spec = FORWARD_PORT;

        if (hdr.event.flow_id == FLOW_F0) {
            meta.flow_f0 = TRUE;
        }

        if (state == STATE_IDS_1) {
            meta.ids_state_1 = TRUE;
        } else if (state == STATE_IDS_2) {
            meta.ids_state_2 = TRUE;
        } else if (state == STATE_MALICIOUS) {
            meta.malicious_flow = TRUE;
        }

        if (meta.flow_f0 == TRUE) {
            if (meta.malicious_flow == TRUE) {
                meta.drop = TRUE;
                next_state = STATE_MALICIOUS;
                standard_metadata.egress_spec = DROP_PORT;
                mark_to_drop(standard_metadata);
            } else if (hdr.event.pattern_feature == FEATURE_STAGE1) {
                meta.pattern_stage1_seen = TRUE;
                next_state = STATE_IDS_1;
            } else if (hdr.event.pattern_feature == FEATURE_STAGE2) {
                meta.pattern_stage2_seen = TRUE;

                if (state == STATE_IDS_1) {
                    next_state = STATE_IDS_2;
                }
            } else if (hdr.event.pattern_feature == FEATURE_STAGE3) {
                meta.pattern_stage3_seen = TRUE;

                if (state == STATE_IDS_2) {
                    next_state = STATE_MALICIOUS;
                }
            } else if (hdr.event.pattern_feature == FEATURE_NONE) {
                next_state = state;
            }
        }

        ids_state_reg.write(0, next_state);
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
