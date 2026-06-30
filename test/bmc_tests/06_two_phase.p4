// Two-phase commit: register tracks phase (0=idle, 1=pending, 2=committed).
// Tests EU (existential until) and deeper reachability.
#include <core.p4>
#include <v1model.p4>

header h_t { bit<8> cmd; }  // cmd: 1=begin, 2=commit, 3=abort
struct headers { h_t h; }
struct metadata { bit<8> phase; }

register<bit<8>>(1) phase_reg;

parser P(packet_in pkt, out headers hdr, inout metadata meta, inout standard_metadata_t sm) {
    state start { pkt.extract(hdr.h); transition accept; }
}
control VC(inout headers hdr, inout metadata meta) { apply {} }
control I(inout headers hdr, inout metadata meta, inout standard_metadata_t sm) {
    bit<8> p;
    apply {
        phase_reg.read(p, 0);
        if (hdr.h.cmd == 1 && p == 0) {
            p = 1;  // idle -> pending
        } else if (hdr.h.cmd == 2 && p == 1) {
            p = 2;  // pending -> committed
        } else if (hdr.h.cmd == 3 && p == 1) {
            p = 0;  // pending -> idle (abort)
        }
        meta.phase = p;
        phase_reg.write(0, p);
        sm.egress_spec = 1;
    }
}
control E(inout headers hdr, inout metadata meta, inout standard_metadata_t sm) { apply {} }
control CC(inout headers hdr, inout metadata meta) { apply {} }
control D(packet_out pkt, in headers hdr) { apply { pkt.emit(hdr.h); } }
V1Switch(P(), VC(), I(), E(), CC(), D()) main;
