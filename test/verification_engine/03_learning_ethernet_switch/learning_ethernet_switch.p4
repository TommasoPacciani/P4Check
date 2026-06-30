// Abstract learning Ethernet switch fixture.

#include <core.p4>
#include <v1model.p4>

typedef bit<48> MacAddr;
typedef bit<9> PortId;

const MacAddr MAC_H1 = 48w1;
const MacAddr MAC_H2 = 48w2;
const MacAddr MAC_H3 = 48w3;

const bit<32> IDX_H1 = 0;
const bit<32> IDX_H2 = 1;
const bit<32> IDX_H3 = 2;

const PortId PORT_NONE = 9w0;
const PortId PORT_H1 = 9w1;
const PortId PORT_H2 = 9w2;
const PortId PORT_H3 = 9w3;
const bit<16> FLOOD_GROUP = 16w1;

header switch_event_t {
    MacAddr dst_mac;
    MacAddr src_mac;
    PortId ingress_port;
    bit<7> pad;
}

struct headers {
    switch_event_t event;
}

struct metadata {
    bit<8> packet_from_h1;
    bit<8> mac_h1_learned;
    bit<8> dst_unknown;
    bit<8> dst_known;
    bit<8> flood;
    bit<8> flood_port1;
    bit<8> flood_port2;
    bit<8> flood_port3;
    bit<8> unicast;
    bit<8> forward;
    bit<8> out_is_inport;
}

register<bit<8>>(3) learned_reg;
register<PortId>(3) port_reg;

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
    bit<32> src_index;
    bit<32> dst_index;
    bit<8> src_modeled;
    bit<8> dst_modeled;
    bit<8> dst_learned;
    bit<8> h1_before;
    PortId dst_port;

    apply {
        meta.packet_from_h1 = 8w0;
        meta.mac_h1_learned = 8w0;
        meta.dst_unknown = 8w0;
        meta.dst_known = 8w0;
        meta.flood = 8w0;
        meta.flood_port1 = 8w0;
        meta.flood_port2 = 8w0;
        meta.flood_port3 = 8w0;
        meta.unicast = 8w0;
        meta.forward = 8w0;
        meta.out_is_inport = 8w0;

        src_index = IDX_H1;
        dst_index = IDX_H1;
        src_modeled = 8w0;
        dst_modeled = 8w0;
        dst_learned = 8w0;
        dst_port = PORT_NONE;

        standard_metadata.egress_spec = PORT_NONE;
        standard_metadata.mcast_grp = 16w0;

        learned_reg.read(h1_before, IDX_H1);

        if (hdr.event.src_mac == MAC_H1) {
            src_index = IDX_H1;
            src_modeled = 8w1;
            meta.packet_from_h1 = 8w1;
        } else if (hdr.event.src_mac == MAC_H2) {
            src_index = IDX_H2;
            src_modeled = 8w1;
        } else if (hdr.event.src_mac == MAC_H3) {
            src_index = IDX_H3;
            src_modeled = 8w1;
        }

        if (hdr.event.dst_mac == MAC_H1) {
            dst_index = IDX_H1;
            dst_modeled = 8w1;
        } else if (hdr.event.dst_mac == MAC_H2) {
            dst_index = IDX_H2;
            dst_modeled = 8w1;
        } else if (hdr.event.dst_mac == MAC_H3) {
            dst_index = IDX_H3;
            dst_modeled = 8w1;
        }

        if (dst_modeled == 8w1) {
            learned_reg.read(dst_learned, dst_index);
            port_reg.read(dst_port, dst_index);
        }

        if (src_modeled == 8w1) {
            learned_reg.write(src_index, 8w1);
            port_reg.write(src_index, hdr.event.ingress_port);
        }

        if (h1_before == 8w1 || meta.packet_from_h1 == 8w1) {
            meta.mac_h1_learned = 8w1;
        }

        if (dst_modeled == 8w1 && dst_learned == 8w1) {
            meta.dst_known = 8w1;
            meta.unicast = 8w1;

            if (dst_port != hdr.event.ingress_port) {
                standard_metadata.egress_spec = dst_port;
                meta.forward = 8w1;
            }
        } else {
            meta.dst_unknown = 8w1;
            meta.flood = 8w1;
            meta.forward = 8w1;
            standard_metadata.mcast_grp = FLOOD_GROUP;

            if (hdr.event.ingress_port != PORT_H1) {
                meta.flood_port1 = 8w1;
            }

            if (hdr.event.ingress_port != PORT_H2) {
                meta.flood_port2 = 8w1;
            }

            if (hdr.event.ingress_port != PORT_H3) {
                meta.flood_port3 = 8w1;
            }
        }

        if (meta.forward == 8w1 &&
            meta.unicast == 8w1 &&
            standard_metadata.egress_spec == hdr.event.ingress_port) {
            meta.out_is_inport = 8w1;
        }

        if (meta.flood == 8w1 &&
            ((meta.flood_port1 == 8w1 && hdr.event.ingress_port == PORT_H1) ||
             (meta.flood_port2 == 8w1 && hdr.event.ingress_port == PORT_H2) ||
             (meta.flood_port3 == 8w1 && hdr.event.ingress_port == PORT_H3))) {
            meta.out_is_inport = 8w1;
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
