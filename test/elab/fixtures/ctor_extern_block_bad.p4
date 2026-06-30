#include <core.p4>

control PipeT<T>(inout T hdr);
package Switch<T>(PipeT<T> pipe);

extern Reg<T> { Reg(); }
extern RegAct<T> { RegAct(Reg<T> reg); }

control PipeBad(inout bit<32> hdr) {
    RegAct<bit<32>>(5) ra;   // reg is block-typed (Reg<T>); a value argument is not an instance
    apply { }
}

Switch(PipeBad()) main;
