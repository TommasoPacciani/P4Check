/*
Own-suite fixture: §8.13 named header initializer with fields written out of
declaration order. The header is declared a, b, c but initialized as
{ c = .., a = .., b = .. }; the elaborator must reorder to a, b, c so the
emitted bytes are 11 22 33 (not the source order 33 11 22).
*/

#include <core.p4>
#include <v1model.p4>

header hdr_t {
    bit<8> a;
    bit<8> b;
    bit<8> c;
}

struct Headers { hdr_t h; }
struct Meta {}

parser p(packet_in pkt, out Headers hdr, inout Meta m, inout standard_metadata_t sm) {
    state start {
        pkt.extract(hdr.h);
        transition accept;
    }
}

control vrfy(inout Headers h, inout Meta m) { apply {} }
control update(inout Headers h, inout Meta m) { apply {} }
control egress(inout Headers h, inout Meta m, inout standard_metadata_t sm) { apply {} }

control deparser(packet_out pkt, in Headers h) {
    apply { pkt.emit(h.h); }
}

control ingress(inout Headers h, inout Meta m, inout standard_metadata_t sm) {
    apply {
        h.h = { c = 8w0x33, a = 8w0x11, b = 8w0x22 };
        sm.egress_spec = 0;
    }
}

V1Switch(p(), vrfy(), ingress(), egress(), update(), deparser()) main;
