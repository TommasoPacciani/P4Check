#include <core.p4>

control PipeT<T>(inout T hdr);
package Switch<T>(PipeT<T> pipe);

// An extern whose constructor takes another extern object (a block-typed
// constructor parameter, §7.2.1) — the tna Hash/RegisterAction shape.
extern Reg<T> { Reg(); }
extern RegAct<T> { RegAct(Reg<T> reg); }

control Pipe1(inout bit<32> hdr) {
    Reg<bit<32>>()      r;
    RegAct<bit<32>>(r)  ra;   // reg : Reg<T=bit<32>>, conformed nominally to r : Reg<bit<32>>
    apply { }
}

Switch(Pipe1()) main;
