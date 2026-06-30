#include <core.p4>

// A minimal generic architecture: the package's type variable T is inferred
// (§sec-target-instantiation) by structurally matching the parser/control
// constructor arguments' apply signatures.
parser  PrsT<T>(packet_in b, out T hdr);
control PipeT<T>(inout T hdr);
package Switch<T>(PrsT<T> p, PipeT<T> pipe);

parser P(packet_in b, out bit<32> hdr) {
    state start { transition accept; }
}

control Pipe1(inout bit<32> hdr) {
    apply { }
}

// T := bit<32>, inferred consistently from P (out bit<32>) and Pipe1 (inout bit<32>).
Switch(P(), Pipe1()) main;
