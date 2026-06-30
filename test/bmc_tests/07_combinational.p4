// Pure combinational logic with no state. Tests formula combinators
// (And, Or, Not, implications) without temporal complexity.
#include <core.p4>
#include <v1model.p4>

header h_t { bit<8> a; bit<8> b; }
struct headers { h_t h; }
struct metadata { bit<8> sum; bit<8> max_val; bit<8> eq; }

parser P(packet_in pkt, out headers hdr, inout metadata meta, inout standard_metadata_t sm) {
    state start { pkt.extract(hdr.h); transition accept; }
}
control VC(inout headers hdr, inout metadata meta) { apply {} }
control I(inout headers hdr, inout metadata meta, inout standard_metadata_t sm) {
    apply {
        meta.sum = hdr.h.a + hdr.h.b;
        if (hdr.h.a >= hdr.h.b) {
            meta.max_val = hdr.h.a;
        } else {
            meta.max_val = hdr.h.b;
        }
        if (hdr.h.a == hdr.h.b) {
            meta.eq = 1;
        } else {
            meta.eq = 0;
        }
        sm.egress_spec = 1;
    }
}
control E(inout headers hdr, inout metadata meta, inout standard_metadata_t sm) { apply {} }
control CC(inout headers hdr, inout metadata meta) { apply {} }
control D(packet_out pkt, in headers hdr) { apply { pkt.emit(hdr.h); } }
V1Switch(P(), VC(), I(), E(), CC(), D()) main;
