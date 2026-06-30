/*
Own-suite fixture: named-argument reordering (§6.8). The action set_ab is
declared (x, y) but called with named arguments in the OPPOSITE order
set_ab(y = 0x22, x = 0x11); the elaborator must bind x=0x11, y=0x22, so the
emitted bytes are 11 22 (a positional misread would give 22 11).
*/

#include <core.p4>
#include <v1model.p4>

header hdr_t {
    bit<8> a;
    bit<8> b;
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
    action set_ab(bit<8> x, bit<8> y) {
        h.h.a = x;
        h.h.b = y;
    }
    apply {
        set_ab(y = 8w0x22, x = 8w0x11);
        sm.egress_spec = 0;
    }
}

V1Switch(p(), vrfy(), ingress(), egress(), update(), deparser()) main;
