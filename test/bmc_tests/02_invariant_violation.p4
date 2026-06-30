// Program with a deliberate invariant violation: drops when x==42.
#include <core.p4>
#include <v1model.p4>

header h_t { bit<8> x; }
struct headers { h_t h; }
struct metadata { bit<8> dropped; }

parser P(packet_in pkt, out headers hdr, inout metadata meta, inout standard_metadata_t sm) {
    state start { pkt.extract(hdr.h); transition accept; }
}
control VC(inout headers hdr, inout metadata meta) { apply {} }
control I(inout headers hdr, inout metadata meta, inout standard_metadata_t sm) {
    apply {
        meta.dropped = 0;
        if (hdr.h.x == 42) {
            meta.dropped = 1;
            mark_to_drop(sm);
        } else {
            sm.egress_spec = 1;
        }
    }
}
control E(inout headers hdr, inout metadata meta, inout standard_metadata_t sm) { apply {} }
control CC(inout headers hdr, inout metadata meta) { apply {} }
control D(packet_out pkt, in headers hdr) { apply { pkt.emit(hdr.h); } }
V1Switch(P(), VC(), I(), E(), CC(), D()) main;
