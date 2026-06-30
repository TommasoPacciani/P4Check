// Case 17: Duplicate packet suppressor.
//
// The packet header is an abstract event record. A singleton register remembers
// whether sequence number zero has already been seen, while metadata exposes
// proposition flags for CTL formulas at ingress.end.

#include <core.p4>
#include <v1model.p4>

const bit<8> FALSE = 8w0;
const bit<8> TRUE = 8w1;

const bit<8> SEQ0 = 8w0;
const bit<9> FORWARD_PORT = 9w1;

header event_h {
    bit<8> seq_no;
}

struct headers {
    event_h event;
}

struct metadata {
    bit<8> seq0_packet;
    bit<8> seq0_seen;
    bit<8> record_seq0;
    bit<8> allow;
    bit<8> drop;
}

register<bit<8>>(1) seq0_seen_reg;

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
    bit<8> seen;

    apply {
        seq0_seen_reg.read(seen, 0);

        meta.seq0_packet = FALSE;
        meta.seq0_seen = FALSE;
        meta.record_seq0 = FALSE;
        meta.allow = TRUE;
        meta.drop = FALSE;
        standard_metadata.egress_spec = FORWARD_PORT;

        if (seen == TRUE) {
            meta.seq0_seen = TRUE;
        }

        if (hdr.event.seq_no == SEQ0) {
            meta.seq0_packet = TRUE;

            if (seen == TRUE) {
                meta.drop = TRUE;
                meta.allow = FALSE;
                mark_to_drop(standard_metadata);
            } else {
                meta.record_seq0 = TRUE;
                seq0_seen_reg.write(0, TRUE);
            }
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
