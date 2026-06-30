// Case 12: DDoS blacklist.
//
// The packet header is an abstract event record. The stateful behavior is kept
// in registers, while metadata exposes proposition flags for CTL formulas.

#include <core.p4>
#include <v1model.p4>

const bit<8> FALSE = 8w0;
const bit<8> TRUE = 8w1;

const bit<8> SRC0 = 8w0;
const bit<8> ATTACK_SIGNATURE = 8w1;
const bit<8> TTL_TICK = 8w1;

const bit<8> STATE_UNBLACKLISTED = 8w0;
const bit<8> STATE_BLACKLISTED = 8w1;
const bit<8> STATE_PENDING_REBLACKLIST = 8w2;
const bit<8> BLACKLIST_TTL = 8w2;

const bit<9> FORWARD_PORT = 9w1;
const bit<9> DROP_PORT = 9w511;

header ddos_event_t {
    bit<8> src_id;
    bit<8> attack_signature;
    bit<8> ttl_tick;
}

struct headers {
    ddos_event_t event;
}

struct metadata {
    bit<8> attack_signature_src0;
    bit<8> src0_packet;
    bit<8> blacklisted_src0;
    bit<8> blacklist_ttl_expired;
    bit<8> unblacklisted_src0;
    bit<8> drop;
}

register<bit<8>>(1) blacklist_state_reg;
register<bit<8>>(1) blacklist_ttl_reg;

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
    bit<8> blacklist_state;
    bit<8> ttl;

    apply {
        meta.attack_signature_src0 = FALSE;
        meta.src0_packet = FALSE;
        meta.blacklisted_src0 = FALSE;
        meta.blacklist_ttl_expired = FALSE;
        meta.unblacklisted_src0 = FALSE;
        meta.drop = FALSE;
        standard_metadata.egress_spec = FORWARD_PORT;

        blacklist_state_reg.read(blacklist_state, 0);
        blacklist_ttl_reg.read(ttl, 0);

        if (hdr.event.src_id == SRC0) {
            meta.src0_packet = TRUE;

            if (hdr.event.attack_signature == ATTACK_SIGNATURE) {
                meta.attack_signature_src0 = TRUE;
            }
        }

        if (blacklist_state == STATE_PENDING_REBLACKLIST) {
            blacklist_state = STATE_BLACKLISTED;
            ttl = BLACKLIST_TTL;
        } else if (blacklist_state == STATE_BLACKLISTED && ttl == 8w0) {
            blacklist_state = STATE_UNBLACKLISTED;
            ttl = 8w0;
            meta.unblacklisted_src0 = TRUE;

            if (meta.attack_signature_src0 == TRUE) {
                blacklist_state = STATE_PENDING_REBLACKLIST;
            }
        } else if (meta.attack_signature_src0 == TRUE) {
            blacklist_state = STATE_BLACKLISTED;
            ttl = BLACKLIST_TTL;
        } else if (blacklist_state == STATE_BLACKLISTED) {
            if (hdr.event.ttl_tick == TTL_TICK && ttl != 8w0) {
                if (ttl == 8w1) {
                    ttl = 8w0;
                    meta.blacklist_ttl_expired = TRUE;
                } else {
                    ttl = ttl - 8w1;
                }
            }
        }

        if (blacklist_state == STATE_BLACKLISTED) {
            meta.blacklisted_src0 = TRUE;

            if (meta.src0_packet == TRUE) {
                meta.drop = TRUE;
                standard_metadata.egress_spec = DROP_PORT;
            }
        }

        blacklist_state_reg.write(0, blacklist_state);
        blacklist_ttl_reg.write(0, ttl);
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
