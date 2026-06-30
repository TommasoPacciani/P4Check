/*
Own-suite fixture: nested bit-slice l-values and r-values on a scalar local.
  - write: m[7:4][3:0] = 0  zeroes the high nibble of m (0xff -> 0x0f)
  - read:  n[7:4][3:1]      selects bits 3..1 of n's high nibble
           n = 0b1011_0100, n[7:4] = 0b1011, [3:1] = 0b101 = 5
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
        bit<8> mm = 8w0b11111111;
        mm[7:4][3:0] = 4w0;
        h.h.a = mm;

        bit<8> n = 8w0b10110100;
        h.h.b = (bit<8>)(n[7:4][3:1]);

        sm.egress_spec = 0;
    }
}

V1Switch(p(), vrfy(), ingress(), egress(), update(), deparser()) main;
