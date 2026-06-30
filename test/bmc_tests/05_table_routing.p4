// Table-driven forwarding: tests BMC with table actions and hit() atoms.
#include <core.p4>
#include <v1model.p4>

header h_t { bit<8> dst; }
struct headers { h_t h; }
struct metadata { bit<8> routed; bit<8> dropped; }

parser P(packet_in pkt, out headers hdr, inout metadata meta, inout standard_metadata_t sm) {
    state start { pkt.extract(hdr.h); transition accept; }
}
control VC(inout headers hdr, inout metadata meta) { apply {} }
control I(inout headers hdr, inout metadata meta, inout standard_metadata_t sm) {
    action forward(bit<9> port) {
        sm.egress_spec = port;
        meta.routed = 1;
    }
    action drop_pkt() {
        mark_to_drop(sm);
        meta.dropped = 1;
    }
    table routing {
        key = { hdr.h.dst : exact; }
        actions = { forward; drop_pkt; }
        default_action = drop_pkt();
    }
    apply {
        meta.routed = 0;
        meta.dropped = 0;
        routing.apply();
    }
}
control E(inout headers hdr, inout metadata meta, inout standard_metadata_t sm) { apply {} }
control CC(inout headers hdr, inout metadata meta) { apply {} }
control D(packet_out pkt, in headers hdr) { apply { pkt.emit(hdr.h); } }
V1Switch(P(), VC(), I(), E(), CC(), D()) main;
