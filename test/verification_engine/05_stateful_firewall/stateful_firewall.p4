// Stateful firewall CTL fixture.
//
// Abstract events:
//   direction == 1: inside to outside
//   direction == 2: outside to inside
//
// Persistent state:
//   0: closed
//   1: SYN sent
//   2: established

#include <core.p4>
#include <v1model.p4>

const bit<8> FLAG_FALSE = 0;
const bit<8> FLAG_TRUE = 1;

const bit<8> DIR_INSIDE = 1;
const bit<8> DIR_OUTSIDE = 2;

const bit<8> STATE_CLOSED = 0;
const bit<8> STATE_SYN_SENT = 1;
const bit<8> STATE_ESTABLISHED = 2;

header event_t {
    bit<8> direction;
    bit<8> syn;
    bit<8> ack;
    bit<8> fin;
}

struct headers {
    event_t event;
}

struct metadata {
    bit<8> syn_from_inside;
    bit<8> synack_from_outside;
    bit<8> inbound_packet;
    bit<8> fin_seen;
    bit<8> state_syn_sent;
    bit<8> state_established;
    bit<8> state_closed;
    bit<8> drop;
    bit<8> allow;
}

register<bit<8>>(1) conn_state;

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
        conn_state.read(state, 0);
        next_state = state;

        meta.syn_from_inside = FLAG_FALSE;
        meta.synack_from_outside = FLAG_FALSE;
        meta.inbound_packet = FLAG_FALSE;
        meta.fin_seen = FLAG_FALSE;
        meta.state_syn_sent = FLAG_FALSE;
        meta.state_established = FLAG_FALSE;
        meta.state_closed = FLAG_FALSE;
        meta.drop = FLAG_FALSE;
        meta.allow = FLAG_FALSE;

        if (state == STATE_SYN_SENT) {
            meta.state_syn_sent = FLAG_TRUE;
        } else if (state == STATE_ESTABLISHED) {
            meta.state_established = FLAG_TRUE;
        } else if (state == STATE_CLOSED) {
            meta.state_closed = FLAG_TRUE;
        }

        if (hdr.event.direction == DIR_INSIDE &&
            hdr.event.syn == FLAG_TRUE &&
            hdr.event.ack == FLAG_FALSE) {
            meta.syn_from_inside = FLAG_TRUE;
        }

        if (hdr.event.direction == DIR_OUTSIDE &&
            hdr.event.syn == FLAG_TRUE &&
            hdr.event.ack == FLAG_TRUE) {
            meta.synack_from_outside = FLAG_TRUE;
        }

        if (hdr.event.direction == DIR_OUTSIDE &&
            meta.synack_from_outside == FLAG_FALSE) {
            meta.inbound_packet = FLAG_TRUE;
        }

        if (hdr.event.fin == FLAG_TRUE) {
            meta.fin_seen = FLAG_TRUE;
        }

        if (meta.synack_from_outside == FLAG_TRUE) {
            if (state == STATE_SYN_SENT) {
                meta.allow = FLAG_TRUE;
                standard_metadata.egress_spec = 1;
            } else {
                meta.drop = FLAG_TRUE;
                mark_to_drop(standard_metadata);
            }
        } else if (meta.inbound_packet == FLAG_TRUE) {
            if (state == STATE_ESTABLISHED) {
                meta.allow = FLAG_TRUE;
                standard_metadata.egress_spec = 1;
            } else {
                meta.drop = FLAG_TRUE;
                mark_to_drop(standard_metadata);
            }
        } else {
            meta.allow = FLAG_TRUE;
            standard_metadata.egress_spec = 1;
        }

        if (meta.fin_seen == FLAG_TRUE) {
            next_state = STATE_CLOSED;
        } else if (meta.syn_from_inside == FLAG_TRUE) {
            next_state = STATE_SYN_SENT;
        } else if (state == STATE_SYN_SENT &&
                   meta.synack_from_outside == FLAG_TRUE) {
            next_state = STATE_ESTABLISHED;
        }

        conn_state.write(0, next_state);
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
