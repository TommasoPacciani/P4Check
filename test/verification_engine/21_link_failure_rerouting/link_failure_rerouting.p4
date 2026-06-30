// Case 21: Link-failure rerouting.
//
// The packet header is an abstract event record. Metadata exposes proposition
// flags for CTL formulas, and a one-entry register stores the active route.

#include <core.p4>
#include <v1model.p4>

const bit<8> FALSE = 8w0;
const bit<8> TRUE = 8w1;

const bit<8> PATH0 = 8w0;
const bit<8> PATH1 = 8w1;

const bit<9> PATH0_PORT = 9w1;
const bit<9> PATH1_PORT = 9w2;

header link_event_t {
    bit<8> link0_down;
    bit<8> link1_up;
}

struct headers {
    link_event_t event;
}

struct metadata {
    bit<8> link0_down;
    bit<8> link1_up;
    bit<8> path0;
    bit<8> path1;
    bit<8> rerouted;
    bit<8> valid_backup_path;
    bit<8> forward;
    bit<8> drop;
}

register<bit<8>>(1) active_path_reg;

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
    bit<8> active_path;

    apply {
        active_path_reg.read(active_path, 0);

        meta.link0_down = FALSE;
        meta.link1_up = FALSE;
        meta.path0 = FALSE;
        meta.path1 = FALSE;
        meta.rerouted = FALSE;
        meta.valid_backup_path = FALSE;
        meta.forward = FALSE;
        meta.drop = FALSE;

        if (hdr.event.link0_down == TRUE) {
            meta.link0_down = TRUE;
        }

        if (hdr.event.link1_up == TRUE) {
            meta.link1_up = TRUE;
        }

        if (active_path != PATH1) {
            active_path = PATH0;
            meta.path0 = TRUE;
        } else {
            meta.path1 = TRUE;
            meta.valid_backup_path = TRUE;
        }

        if (meta.link0_down == TRUE) {
            if (meta.link1_up == TRUE) {
                meta.path1 = TRUE;
                meta.rerouted = TRUE;
                meta.valid_backup_path = TRUE;
                active_path = PATH1;
                if (meta.path0 != TRUE) {
                    meta.forward = TRUE;
                    standard_metadata.egress_spec = PATH1_PORT;
                }
            } else {
                meta.drop = TRUE;
                mark_to_drop(standard_metadata);
            }
        } else if (active_path == PATH1) {
            meta.path1 = TRUE;
            meta.rerouted = TRUE;
            meta.valid_backup_path = TRUE;
            meta.forward = TRUE;
            standard_metadata.egress_spec = PATH1_PORT;
        } else {
            meta.forward = TRUE;
            standard_metadata.egress_spec = PATH0_PORT;
        }

        active_path_reg.write(0, active_path);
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
