#include <core.p4>

parser  PrsT<T>(packet_in b, out T hdr);
control PipeT<T>(inout T hdr);
package Switch<T>(PrsT<T> p, PipeT<T> pipe);

// The interface PrsT<T> has two parameters; this parser introduces a third,
// non-@optional parameter, which structural conformance rejects.
parser PBig(packet_in b, out bit<32> hdr, out bit<8> extra) {
    state start { transition accept; }
}

control Pipe1(inout bit<32> hdr) {
    apply { }
}

Switch(PBig(), Pipe1()) main;
