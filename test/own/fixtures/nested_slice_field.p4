/*
Own-suite fixture: nested bit-slices on HEADER FIELDS (the Object cell path,
distinct from a scalar local).
  - write: h.h.a[7:4][3:0] = 0  zeroes a's high nibble (0xff -> 0x0f)
  - read:  h.h.b[7:4][3:1]      0b1011_0100 -> [7:4]=0b1011 -> [3:1]=0b101 = 5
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
    apply {
        h.h.a = 8w0b11111111;
        h.h.a[7:4][3:0] = 4w0;

        h.h.b = 8w0b10110100;
        h.h.b = (bit<8>)(h.h.b[7:4][3:1]);

        sm.egress_spec = 0;
    }
}

V1Switch(p(), vrfy(), ingress(), egress(), update(), deparser()) main;
