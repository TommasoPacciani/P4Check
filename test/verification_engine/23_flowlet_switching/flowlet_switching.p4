// Case 23: flowlet switching.
//
// The abstract event header drives one tracked flow, f0. A singleton active
// register and path register model the currently open f0 flowlet.

#include <core.p4>
#include <v1model.p4>

const bit<8> FALSE = 8w0;
const bit<8> TRUE = 8w1;

const bit<8> FLOW_F0 = 8w0;
const bit<8> PATH_0 = 8w0;
const bit<8> PATH_1 = 8w1;
const bit<9> FORWARD_PORT = 9w1;

header flowlet_event_h {
    bit<8> flow_id;
    bit<8> idle_timeout;
    bit<8> choose_path;
}

struct headers {
    flowlet_event_h event;
}

struct metadata {
    bit<8> flow_f0;
    bit<8> flowlet_active_f0;
    bit<8> flowlet_timeout_f0;
    bit<8> new_flowlet_f0;
    bit<8> path0;
    bit<8> path1;
}

register<bit<8>>(1) flowlet_active_f0_reg;
register<bit<8>>(1) flowlet_path_f0_reg;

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
    bit<8> active_value;
    bit<8> path_value;

    apply {
        flowlet_active_f0_reg.read(active_value, 0);
        flowlet_path_f0_reg.read(path_value, 0);

        meta.flow_f0 = FALSE;
        meta.flowlet_active_f0 = FALSE;
        meta.flowlet_timeout_f0 = FALSE;
        meta.new_flowlet_f0 = FALSE;
        meta.path0 = FALSE;
        meta.path1 = FALSE;

        if (active_value != TRUE) {
            active_value = FALSE;
        }

        if (path_value != PATH_0) {
            path_value = PATH_1;
        }

        if (hdr.event.flow_id == FLOW_F0) {
            meta.flow_f0 = TRUE;

            if (hdr.event.idle_timeout == TRUE && active_value == TRUE) {
                meta.flowlet_timeout_f0 = TRUE;
                active_value = FALSE;
            }

            if (active_value == FALSE) {
                meta.new_flowlet_f0 = TRUE;
                active_value = TRUE;

                if (hdr.event.choose_path == PATH_1) {
                    path_value = PATH_1;
                } else {
                    path_value = PATH_0;
                }
            }
        }

        if (active_value == TRUE) {
            meta.flowlet_active_f0 = TRUE;

            if (path_value == PATH_0) {
                meta.path0 = TRUE;
            } else {
                meta.path1 = TRUE;
            }
        } else {
            path_value = PATH_0;
        }

        flowlet_active_f0_reg.write(0, active_value);
        flowlet_path_f0_reg.write(0, path_value);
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
