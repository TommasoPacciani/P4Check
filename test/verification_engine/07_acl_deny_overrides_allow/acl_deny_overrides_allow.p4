#include <core.p4>
#include <v1model.p4>

const bit<8> FALSE = 8w0;
const bit<8> TRUE = 8w1;
const bit<9> FORWARD_PORT = 9w1;
const bit<9> DROP_PORT = 9w511;

header acl_t {
    bit<8> src_id;
    bit<8> dst_id;
    bit<8> proto;
}

struct headers {
    acl_t acl;
}

struct metadata {
    bit<8> allow_match;
    bit<8> deny_match;
    bit<8> drop;
    bit<8> forward;
}

parser ParserImpl(packet_in packet,
                  out headers hdr,
                  inout metadata meta,
                  inout standard_metadata_t standard_metadata) {
    state start {
        packet.extract(hdr.acl);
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
        meta.allow_match = FALSE;
        meta.deny_match = FALSE;
        meta.drop = FALSE;
        meta.forward = FALSE;

        if (hdr.acl.src_id == 8w10 && hdr.acl.dst_id == 8w20) {
            meta.allow_match = TRUE;
        }

        if (hdr.acl.dst_id == 8w20 && hdr.acl.proto == 8w6) {
            meta.deny_match = TRUE;
        }

        if (meta.deny_match == TRUE) {
            meta.drop = TRUE;
            meta.forward = FALSE;
            standard_metadata.egress_spec = DROP_PORT;
        } else if (meta.allow_match == TRUE) {
            meta.drop = FALSE;
            meta.forward = TRUE;
            standard_metadata.egress_spec = FORWARD_PORT;
        } else {
            meta.drop = TRUE;
            meta.forward = FALSE;
            standard_metadata.egress_spec = DROP_PORT;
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
        packet.emit(hdr.acl);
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
