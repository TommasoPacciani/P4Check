// Case 16: Bloom-filter membership tracker.
//
// The packet header is an abstract event record. Metadata exposes proposition
// flags for CTL formulas, while one-entry registers store persistent Bloom bits.

#include <core.p4>
#include <v1model.p4>

const bit<8> FALSE = 8w0;
const bit<8> TRUE = 8w1;
const bit<9> FORWARD_PORT = 9w1;

header bloom_event_t {
    bit<8> insert_item0;
    bit<8> insert_item1;
    bit<8> query_item0;
}

struct headers {
    bloom_event_t event;
}

struct metadata {
    bit<8> insert_item0;
    bit<8> insert_item1;
    bit<8> query_item0;
    bit<8> bloom_bit0_set;
    bit<8> bloom_bit1_set;
    bit<8> bloom_bit2_set;
    bit<8> bits_item0_set;
    bit<8> definitely_absent_item0;
    bit<8> bloom_maybe_present_item0;
}

register<bit<8>>(1) bloom_bit0_reg;
register<bit<8>>(1) bloom_bit1_reg;
register<bit<8>>(1) bloom_bit2_reg;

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
    bit<8> bit0;
    bit<8> bit1;
    bit<8> bit2;

    apply {
        bloom_bit0_reg.read(bit0, 0);
        bloom_bit1_reg.read(bit1, 0);
        bloom_bit2_reg.read(bit2, 0);

        meta.insert_item0 = FALSE;
        meta.insert_item1 = FALSE;
        meta.query_item0 = FALSE;
        meta.bloom_bit0_set = FALSE;
        meta.bloom_bit1_set = FALSE;
        meta.bloom_bit2_set = FALSE;
        meta.bits_item0_set = FALSE;
        meta.definitely_absent_item0 = FALSE;
        meta.bloom_maybe_present_item0 = FALSE;

        if (hdr.event.insert_item0 == TRUE) {
            meta.insert_item0 = TRUE;
            bit0 = TRUE;
            bit2 = TRUE;
            bloom_bit0_reg.write(0, bit0);
            bloom_bit2_reg.write(0, bit2);
        }

        if (hdr.event.insert_item1 == TRUE) {
            meta.insert_item1 = TRUE;
            bit1 = TRUE;
            bit2 = TRUE;
            bloom_bit1_reg.write(0, bit1);
            bloom_bit2_reg.write(0, bit2);
        }

        if (bit0 == TRUE) {
            meta.bloom_bit0_set = TRUE;
        }

        if (bit1 == TRUE) {
            meta.bloom_bit1_set = TRUE;
        }

        if (bit2 == TRUE) {
            meta.bloom_bit2_set = TRUE;
        }

        if (bit0 == TRUE && bit2 == TRUE) {
            meta.bits_item0_set = TRUE;
        }

        if (hdr.event.query_item0 == TRUE) {
            meta.query_item0 = TRUE;

            if (meta.bits_item0_set == TRUE) {
                meta.bloom_maybe_present_item0 = TRUE;
            } else {
                meta.definitely_absent_item0 = TRUE;
            }
        }

        standard_metadata.egress_spec = FORWARD_PORT;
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
