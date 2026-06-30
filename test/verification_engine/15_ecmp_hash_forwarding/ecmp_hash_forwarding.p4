// Case 15: ECMP hash-based forwarding.
//
// The fixture computes a small abstract hash over packet fields and uses it to
// choose between two equal-cost next hops. Metadata mirrors proposition flags
// for CTL formulas at ingress.end.

#include <core.p4>
#include <v1model.p4>

const bit<8> FALSE = 8w0;
const bit<8> TRUE = 8w1;
const bit<8> FLOW_F0 = 8w0;
const bit<8> HASH_SPLIT = 8w128;
const bit<8> NEXTHOP_NONE = 8w0;
const bit<8> NEXTHOP_PATH0 = 8w1;
const bit<8> NEXTHOP_PATH1 = 8w2;
const bit<9> DROP_PORT = 9w511;
const bit<9> PATH0_PORT = 9w1;
const bit<9> PATH1_PORT = 9w2;

header ecmp_t {
    bit<8> flow_id;
    bit<8> src_id;
    bit<8> dst_id;
    bit<8> hash_key;
    bit<8> route_change;
}

struct headers {
    ecmp_t ecmp;
}

struct metadata {
    bit<8> flow_f0;
    bit<8> hash_path0;
    bit<8> hash_path1;
    bit<8> route_change;
    bit<8> path0;
    bit<8> path1;
    bit<8> valid_nexthop;
    bit<8> forward;
    bit<8> computed_hash;
    bit<8> selected_nexthop;
}

parser ParserImpl(packet_in packet,
                  out headers hdr,
                  inout metadata meta,
                  inout standard_metadata_t standard_metadata) {
    state start {
        packet.extract(hdr.ecmp);
        transition accept;
    }
}

control verifyChecksum(inout headers hdr, inout metadata meta) {
    apply { }
}

control ingress(inout headers hdr,
                inout metadata meta,
                inout standard_metadata_t standard_metadata) {
    bit<8> hash_value;

    apply {
        meta.flow_f0 = FALSE;
        meta.hash_path0 = FALSE;
        meta.hash_path1 = FALSE;
        meta.route_change = FALSE;
        meta.path0 = FALSE;
        meta.path1 = FALSE;
        meta.valid_nexthop = FALSE;
        meta.forward = FALSE;
        meta.computed_hash = 8w0;
        meta.selected_nexthop = NEXTHOP_NONE;
        standard_metadata.egress_spec = DROP_PORT;

        hash_value = hdr.ecmp.flow_id;
        hash_value = hash_value + hdr.ecmp.src_id;
        hash_value = hash_value + hdr.ecmp.dst_id;
        hash_value = hash_value + hdr.ecmp.hash_key;
        meta.computed_hash = hash_value;

        if (hdr.ecmp.flow_id == FLOW_F0) {
            meta.flow_f0 = TRUE;
        }

        if (hdr.ecmp.route_change != FALSE) {
            meta.route_change = TRUE;
        }

        if (hash_value < HASH_SPLIT) {
            meta.hash_path0 = TRUE;
        } else {
            meta.hash_path1 = TRUE;
        }

        if (meta.flow_f0 == TRUE) {
            if (meta.route_change == TRUE) {
                if (meta.hash_path0 == TRUE) {
                    meta.path1 = TRUE;
                    meta.selected_nexthop = NEXTHOP_PATH1;
                } else {
                    meta.path0 = TRUE;
                    meta.selected_nexthop = NEXTHOP_PATH0;
                }
            } else if (meta.hash_path0 == TRUE) {
                meta.path0 = TRUE;
                meta.selected_nexthop = NEXTHOP_PATH0;
            } else {
                meta.path1 = TRUE;
                meta.selected_nexthop = NEXTHOP_PATH1;
            }
        }

        if (meta.selected_nexthop == NEXTHOP_PATH0) {
            meta.valid_nexthop = TRUE;
            meta.forward = TRUE;
            standard_metadata.egress_spec = PATH0_PORT;
        } else if (meta.selected_nexthop == NEXTHOP_PATH1) {
            meta.valid_nexthop = TRUE;
            meta.forward = TRUE;
            standard_metadata.egress_spec = PATH1_PORT;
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
        packet.emit(hdr.ecmp);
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
