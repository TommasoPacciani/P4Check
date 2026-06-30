#include <core.p4>

parser  PrsT<T>(packet_in b, out T hdr);
control PipeT<T>(inout T hdr);
package Switch<T>(PrsT<T> p, PipeT<T> pipe);

parser P(packet_in b, out bit<32> hdr) {
    state start { transition accept; }
}

// The interface parameter is `inout T`; this implementation declares `in`, a
// direction mismatch under structural apply-signature conformance (§6.8).
control PipeBadDir(in bit<32> hdr) {
    apply { }
}

Switch(P(), PipeBadDir()) main;
