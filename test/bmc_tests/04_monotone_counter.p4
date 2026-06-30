// Monotone counter: increments up to 3 then saturates.
// Tests safety-monitor (nested AG) and bounded reachability.
#include <core.p4>
#include <v1model.p4>

header h_t { bit<8> x; }
struct headers { h_t h; }
struct metadata { bit<8> count_before; bit<8> count_after; }

register<bit<8>>(1) counter_reg;

parser P(packet_in pkt, out headers hdr, inout metadata meta, inout standard_metadata_t sm) {
    state start { pkt.extract(hdr.h); transition accept; }
}
control VC(inout headers hdr, inout metadata meta) { apply {} }
control I(inout headers hdr, inout metadata meta, inout standard_metadata_t sm) {
    bit<8> c;
    apply {
        counter_reg.read(c, 0);
        meta.count_before = c;
        if (c < 3) {
            c = c + 1;
        }
        meta.count_after = c;
        counter_reg.write(0, c);
        sm.egress_spec = 1;
    }
}
control E(inout headers hdr, inout metadata meta, inout standard_metadata_t sm) { apply {} }
control CC(inout headers hdr, inout metadata meta) { apply {} }
control D(packet_out pkt, in headers hdr) { apply { pkt.emit(hdr.h); } }
V1Switch(P(), VC(), I(), E(), CC(), D()) main;
