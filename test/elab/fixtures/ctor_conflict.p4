#include <core.p4>

parser  PrsT<T>(packet_in b, out T hdr);
control PipeT<T>(inout T hdr);
package Switch<T>(PrsT<T> p, PipeT<T> pipe);

parser P(packet_in b, out bit<32> hdr) {
    state start { transition accept; }
}

control Pipe2(inout bit<16> hdr) {
    apply { }
}

// P forces T := bit<32>, Pipe2 forces T := bit<16>: inconsistent across args, so
// unification of the threaded substitution conflicts (§sec-target-instantiation).
Switch(P(), Pipe2()) main;
