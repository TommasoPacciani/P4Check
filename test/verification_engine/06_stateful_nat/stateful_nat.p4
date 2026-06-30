// Case 6: stateful NAT.
//
// The packet header is an abstract event record. The stateful behavior is kept
// in registers, while metadata exposes proposition flags for CTL formulas.

#include <core.p4>
#include <v1model.p4>

const bit<8> FALSE = 0;
const bit<8> TRUE = 1;

const bit<8> EVENT_NONE = 0;
const bit<8> EVENT_PRIVATE_TO_PUBLIC = 1;
const bit<8> EVENT_PUBLIC_REPLY = 2;

const bit<8> PUBLIC_ADDR = 200;
const bit<8> PUBLIC_PORT_0 = 64;
const bit<8> PUBLIC_PORT_1 = 65;

const bit<9> FORWARD_PORT = 9w1;
const bit<9> DROP_PORT = 9w511;

header event_h {
    bit<8> event_type;
    bit<8> flow_id;
    bit<8> src_addr;
    bit<8> dst_addr;
    bit<8> src_port;
    bit<8> dst_port;
}

struct headers {
    event_h event;
}

struct metadata {
    bit<8> private_to_public;
    bit<8> mapping_allocated;
    bit<8> translated_src;
    bit<8> public_reply;
    bit<8> reverse_mapping_hit;
    bit<8> translated_dst;
    bit<8> drop;
    bit<8> mapping_conflict;
}

register<bit<8>>(2) slot_valid_reg;
register<bit<8>>(2) internal_addr_reg;
register<bit<8>>(2) internal_port_reg;
register<bit<8>>(2) public_port_reg;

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
    bit<8> slot0_valid;
    bit<8> slot1_valid;
    bit<8> slot0_addr;
    bit<8> slot1_addr;
    bit<8> slot0_internal_port;
    bit<8> slot1_internal_port;
    bit<8> slot0_public_port;
    bit<8> slot1_public_port;

    apply {
        meta.private_to_public = FALSE;
        meta.mapping_allocated = FALSE;
        meta.translated_src = FALSE;
        meta.public_reply = FALSE;
        meta.reverse_mapping_hit = FALSE;
        meta.translated_dst = FALSE;
        meta.drop = FALSE;
        meta.mapping_conflict = FALSE;
        standard_metadata.egress_spec = FORWARD_PORT;

        slot_valid_reg.read(slot0_valid, 0);
        slot_valid_reg.read(slot1_valid, 1);
        internal_addr_reg.read(slot0_addr, 0);
        internal_addr_reg.read(slot1_addr, 1);
        internal_port_reg.read(slot0_internal_port, 0);
        internal_port_reg.read(slot1_internal_port, 1);
        public_port_reg.read(slot0_public_port, 0);
        public_port_reg.read(slot1_public_port, 1);

        if (hdr.event.event_type == EVENT_PRIVATE_TO_PUBLIC) {
            meta.private_to_public = TRUE;
            meta.mapping_allocated = TRUE;
            meta.translated_src = TRUE;

            if (hdr.event.flow_id == 0) {
                slot_valid_reg.write(0, TRUE);
                internal_addr_reg.write(0, hdr.event.src_addr);
                internal_port_reg.write(0, hdr.event.src_port);
                public_port_reg.write(0, PUBLIC_PORT_0);

                slot0_valid = TRUE;
                slot0_addr = hdr.event.src_addr;
                slot0_internal_port = hdr.event.src_port;
                slot0_public_port = PUBLIC_PORT_0;
                hdr.event.src_addr = PUBLIC_ADDR;
                hdr.event.src_port = PUBLIC_PORT_0;
            } else {
                slot_valid_reg.write(1, TRUE);
                internal_addr_reg.write(1, hdr.event.src_addr);
                internal_port_reg.write(1, hdr.event.src_port);
                public_port_reg.write(1, PUBLIC_PORT_1);

                slot1_valid = TRUE;
                slot1_addr = hdr.event.src_addr;
                slot1_internal_port = hdr.event.src_port;
                slot1_public_port = PUBLIC_PORT_1;
                hdr.event.src_addr = PUBLIC_ADDR;
                hdr.event.src_port = PUBLIC_PORT_1;
            }
        } else if (hdr.event.event_type == EVENT_PUBLIC_REPLY) {
            meta.public_reply = TRUE;

            if (hdr.event.dst_port == PUBLIC_PORT_0 &&
                slot0_valid == TRUE &&
                slot0_public_port == PUBLIC_PORT_0) {
                meta.reverse_mapping_hit = TRUE;
                meta.translated_dst = TRUE;
                hdr.event.dst_addr = slot0_addr;
                hdr.event.dst_port = slot0_internal_port;
            } else if (hdr.event.dst_port == PUBLIC_PORT_1 &&
                       slot1_valid == TRUE &&
                       slot1_public_port == PUBLIC_PORT_1) {
                meta.reverse_mapping_hit = TRUE;
                meta.translated_dst = TRUE;
                hdr.event.dst_addr = slot1_addr;
                hdr.event.dst_port = slot1_internal_port;
            } else {
                meta.drop = TRUE;
                standard_metadata.egress_spec = DROP_PORT;
            }
        }

        if (slot0_valid == TRUE &&
            slot1_valid == TRUE &&
            slot0_public_port == slot1_public_port) {
            meta.mapping_conflict = TRUE;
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
