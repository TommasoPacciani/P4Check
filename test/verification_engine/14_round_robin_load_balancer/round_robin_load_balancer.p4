#include <core.p4>
#include <v1model.p4>

const bit<8> FLAG_FALSE = 0;
const bit<8> FLAG_TRUE = 1;
const bit<9> DEFAULT_PORT = 1;

header event_t {
    bit<8> new_flow;
    bit<8> backend0_up;
    bit<8> backend1_up;
}

struct headers {
    event_t event;
}

struct metadata {
    bit<8> new_flow;
    bit<8> backend0_up;
    bit<8> backend1_up;
    bit<8> assigned;
    bit<8> backend0_selected;
    bit<8> backend1_selected;
    bit<8> selection_conflict;
}

register<bit<8>>(1) next_backend;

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
    bit<8> next;

    apply {
        meta.backend0_up = hdr.event.backend0_up;
        meta.backend1_up = hdr.event.backend1_up;
        meta.assigned = FLAG_FALSE;
        meta.backend0_selected = FLAG_FALSE;
        meta.backend1_selected = FLAG_FALSE;
        meta.selection_conflict = FLAG_FALSE;

        if (hdr.event.new_flow == FLAG_TRUE) {
            meta.new_flow = FLAG_TRUE;
        } else {
            meta.new_flow = FLAG_FALSE;
        }

        next_backend.read(next, 0);
        if (next != FLAG_FALSE) {
            next = FLAG_TRUE;
        }

        if (meta.new_flow == FLAG_TRUE) {
            if (meta.backend0_up == FLAG_TRUE && meta.backend1_up == FLAG_TRUE) {
                if (next == FLAG_FALSE) {
                    meta.backend0_selected = FLAG_TRUE;
                    next = FLAG_TRUE;
                } else {
                    meta.backend1_selected = FLAG_TRUE;
                    next = FLAG_FALSE;
                }
                meta.assigned = FLAG_TRUE;
            } else if (meta.backend0_up == FLAG_TRUE) {
                meta.backend0_selected = FLAG_TRUE;
                meta.assigned = FLAG_TRUE;
                next = FLAG_TRUE;
            } else if (meta.backend1_up == FLAG_TRUE) {
                meta.backend1_selected = FLAG_TRUE;
                meta.assigned = FLAG_TRUE;
                next = FLAG_FALSE;
            }
        }

        if (meta.backend0_selected == FLAG_TRUE &&
            meta.backend1_selected == FLAG_TRUE) {
            meta.selection_conflict = FLAG_TRUE;
        }

        next_backend.write(0, next);
        standard_metadata.egress_spec = DEFAULT_PORT;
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
