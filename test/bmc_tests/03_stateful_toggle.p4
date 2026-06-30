// Stateful toggle: register flips between 0 and 1 on each packet.
// Tests multi-step BMC with persistent state.
#include <core.p4>
#include <v1model.p4>

header h_t { bit<8> x; }
struct headers { h_t h; }
struct metadata { bit<8> state_before; bit<8> state_after; }

register<bit<8>>(1) toggle_reg;

parser P(packet_in pkt, out headers hdr, inout metadata meta, inout standard_metadata_t sm) {
    state start { pkt.extract(hdr.h); transition accept; }
}
control VC(inout headers hdr, inout metadata meta) { apply {} }
control I(inout headers hdr, inout metadata meta, inout standard_metadata_t sm) {
    bit<8> current;
    apply {
        toggle_reg.read(current, 0);
        meta.state_before = current;
        if (current == 0) {
            current = 1;
        } else {
            current = 0;
        }
        meta.state_after = current;
        toggle_reg.write(0, current);
        sm.egress_spec = 1;
    }
}
control E(inout headers hdr, inout metadata meta, inout standard_metadata_t sm) { apply {} }
control CC(inout headers hdr, inout metadata meta) { apply {} }
control D(packet_out pkt, in headers hdr) { apply { pkt.emit(hdr.h); } }
V1Switch(P(), VC(), I(), E(), CC(), D()) main;
