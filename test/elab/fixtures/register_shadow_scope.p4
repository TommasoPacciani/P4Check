#include <core.p4>
#include <v1model.p4>

header myhdr_t {
    bit<8> idx;
}

struct Headers { myhdr_t myhdr; }
struct Meta {}

parser p(packet_in b, out Headers h, inout Meta m, inout standard_metadata_t sm) {
    state start { b.extract(h.myhdr); transition accept; }
}

// Shared, top-level register g : bit<8>.
register<bit<8>>(256) g;

control ingress(inout Headers h, inout Meta m, inout standard_metadata_t sm) {
    // Block-local register g : bit<16> SHADOWS the top-level g : bit<8>.
    // Scoped resolution must bind this `g` (generative tier) here, so the read
    // below type-checks at bit<16>. A flat-by-name table would collapse the two
    // `g`s and mis-type one of the reads.
    register<bit<16>>(8) g;
    apply {
        bit<16> x;
        g.read(x, (bit<32>) h.myhdr.idx);
        g.write((bit<32>) h.myhdr.idx, x);
    }
}

control egress(inout Headers h, inout Meta m, inout standard_metadata_t sm) {
    apply {
        // No local `g`: this must resolve to the top-level bit<8> g (shared tier).
        bit<8> y;
        g.read(y, (bit<32>) h.myhdr.idx);
        g.write((bit<32>) h.myhdr.idx, y);
    }
}

control deparser(packet_out b, in Headers h) { apply { b.emit(h.myhdr); } }
control vrfy(inout Headers h, inout Meta m) { apply {} }
control update(inout Headers h, inout Meta m) { apply {} }

V1Switch(p(), vrfy(), ingress(), egress(), update(), deparser()) main;
