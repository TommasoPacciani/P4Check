// Case 13: TCP handshake tracker.
//
// The packet header is an abstract TCP event record. A singleton register holds
// the connection phase, while metadata exposes proposition flags for CTL
// formulas at ingress.end.

#include <core.p4>
#include <v1model.p4>

const bit<8> FALSE = 8w0;
const bit<8> TRUE = 8w1;

const bit<8> DIR_CLIENT = 8w1;
const bit<8> DIR_SERVER = 8w2;

const bit<8> TCP_FLAG_SYN = 8w2;
const bit<8> TCP_FLAG_ACK = 8w16;
const bit<8> TCP_FLAG_DATA = 8w32;

const bit<8> STATE_NONE = 8w0;
const bit<8> STATE_SYN_SENT = 8w1;
const bit<8> STATE_SYNACK_SEEN = 8w2;
const bit<8> STATE_ESTABLISHED = 8w3;

const bit<9> FORWARD_PORT = 9w1;
const bit<9> DROP_PORT = 9w511;

header tcp_event_t {
    bit<8> direction;
    bit<8> flags;
}

struct headers {
    tcp_event_t event;
}

struct metadata {
    bit<8> syn_from_client;
    bit<8> synack_from_server;
    bit<8> ack_from_client;
    bit<8> data_packet;
    bit<8> state_syn_sent;
    bit<8> state_synack_seen;
    bit<8> state_established;
    bit<8> drop;
    bit<8> allow;
}

register<bit<8>>(1) handshake_state_reg;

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
        handshake_state_reg.read(state, 0);
        next_state = state;

        meta.syn_from_client = FALSE;
        meta.synack_from_server = FALSE;
        meta.ack_from_client = FALSE;
        meta.data_packet = FALSE;
        meta.state_syn_sent = FALSE;
        meta.state_synack_seen = FALSE;
        meta.state_established = FALSE;
        meta.drop = FALSE;
        meta.allow = TRUE;
        standard_metadata.egress_spec = FORWARD_PORT;

        if (state == STATE_SYN_SENT) {
            meta.state_syn_sent = TRUE;
        } else if (state == STATE_SYNACK_SEEN) {
            meta.state_synack_seen = TRUE;
        } else if (state == STATE_ESTABLISHED) {
            meta.state_established = TRUE;
        }

        if ((hdr.event.flags & TCP_FLAG_DATA) != FALSE) {
            meta.data_packet = TRUE;
        }

        if (hdr.event.direction == DIR_CLIENT &&
            (hdr.event.flags & TCP_FLAG_SYN) != FALSE &&
            (hdr.event.flags & TCP_FLAG_ACK) == FALSE &&
            meta.data_packet == FALSE) {
            meta.syn_from_client = TRUE;
        }

        if (hdr.event.direction == DIR_SERVER &&
            (hdr.event.flags & TCP_FLAG_SYN) != FALSE &&
            (hdr.event.flags & TCP_FLAG_ACK) != FALSE &&
            meta.data_packet == FALSE) {
            meta.synack_from_server = TRUE;
        }

        if (hdr.event.direction == DIR_CLIENT &&
            (hdr.event.flags & TCP_FLAG_ACK) != FALSE &&
            (hdr.event.flags & TCP_FLAG_SYN) == FALSE &&
            meta.data_packet == FALSE) {
            meta.ack_from_client = TRUE;
        }

        if (meta.syn_from_client == TRUE) {
            next_state = STATE_SYN_SENT;
        } else if (state == STATE_SYN_SENT &&
                   meta.synack_from_server == TRUE) {
            next_state = STATE_SYNACK_SEEN;
        } else if (state == STATE_SYNACK_SEEN &&
                   meta.ack_from_client == TRUE) {
            next_state = STATE_ESTABLISHED;
        }

        if (meta.data_packet == TRUE && state != STATE_ESTABLISHED) {
            meta.drop = TRUE;
            meta.allow = FALSE;
            standard_metadata.egress_spec = DROP_PORT;
        }

        handshake_state_reg.write(0, next_state);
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
