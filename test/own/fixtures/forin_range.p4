/*
Own-suite fixture: for-in over an inclusive range (SForIn / VRange).
Sums 1..n into h.h.sum. An empty range (n = 0) runs zero iterations.
*/

#include <core.p4>
#include <v1model.p4>

header hdr_t {
    bit<8>  n;
    bit<32> sum;
}

struct Headers { hdr_t h; }
struct Meta {}

parser p(packet_in b, out Headers h, inout Meta m, inout standard_metadata_t sm) {
    state start {
        b.extract(h.h);
        transition accept;
    }
}

control vrfy(inout Headers h, inout Meta m) { apply {} }
control update(inout Headers h, inout Meta m) { apply {} }
control egress(inout Headers h, inout Meta m, inout standard_metadata_t sm) { apply {} }

control deparser(packet_out b, in Headers h) {
    apply { b.emit(h.h); }
}

control ingress(inout Headers h, inout Meta m, inout standard_metadata_t sm) {
    apply {
        h.h.sum = 0;
        for (bit<8> i in 1 .. h.h.n) {
            h.h.sum = h.h.sum + (bit<32>)i;
        }
        sm.egress_spec = 0;
    }
}

V1Switch(p(), vrfy(), ingress(), egress(), update(), deparser()) main;
