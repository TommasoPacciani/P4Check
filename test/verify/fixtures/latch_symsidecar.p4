#include <core.p4>
#include <v1model.p4>

// CONTROLLED PROBE for SMT array extensional equality in the k-induction /
// lasso-closure STEP. Identical to latch.p4 -- same global 1-slot alarm register
// at index 0, same provable absorbing property G(alarm_state==1 -> X alarm_state==1)
// driven solely by that global latch -- PLUS one extra "sidecar" register: a
// 16-slot array latched per-source at a SYMBOLIC index. The sidecar is monotone
// (per-slot sticky) and is never read by the property, so the property remains
// exactly as provable as latch.p4's. The ONLY thing the sidecar changes is the
// persistent joint state: the automaton lasso-closure 'stateEq' must now discharge
// extensional equality over a symbolic-index SymArray. So:
//   * Proved   -> array extensional equality is NOT a wall (Z3 discharges it).
//   * Unknown  -> array extensional equality in the inductive step IS a wall.
// The baseline is latch.p4 with the same property (Proved under SymbolicTable Fixed).

header ethernet_t {
    bit<48> dstAddr;
    bit<48> srcAddr;
    bit<16> etherType;
}

struct headers {
    ethernet_t ethernet;
}

struct metadata {
    bit<4> idx;          // per-source sidecar index (low bits of src MAC)
    bit<1> is_bad;
    bit<1> alarm_state;  // GLOBAL latch value after this packet (snapshot target)
}

parser MyParser(packet_in pkt,
                out headers hdr,
                inout metadata meta,
                inout standard_metadata_t std) {
    state start {
        pkt.extract(hdr.ethernet);
        transition accept;
    }
}

control MyVerifyChecksum(inout headers hdr, inout metadata meta) {
    apply { }
}

control MyIngress(inout headers hdr,
                  inout metadata meta,
                  inout standard_metadata_t std) {

    register<bit<1>>(1)  alarm;   // GLOBAL latch at index 0 -- drives the property
    register<bit<1>>(16) side;    // per-source sidecar at a SYMBOLIC index -- state only

    action mark_bad() { meta.is_bad = 1; }
    action allow()    { meta.is_bad = 0; }

    table classify {
        key     = { hdr.ethernet.srcAddr : ternary; }
        actions = { mark_bad; allow; NoAction; }
        default_action = NoAction();
    }

    apply {
        meta.idx    = (bit<4>) hdr.ethernet.srcAddr;
        meta.is_bad = 0;
        classify.apply();

        // Global latch (index 0) -- exactly latch.p4; this alone drives the property.
        bit<1> a;
        alarm.read(a, 0);
        a = a | meta.is_bad;
        alarm.write(0, a);
        meta.alarm_state = a;

        // Sidecar: per-slot sticky latch at a SYMBOLIC index. Monotone, never read
        // by the property -- present only to put a symbolic-index SymArray into the
        // persistent joint state that the lasso-closure stateEq must compare.
        bit<1> s;
        side.read(s, (bit<32>) meta.idx);
        s = s | meta.is_bad;
        side.write((bit<32>) meta.idx, s);

        if (a == 1) {
            mark_to_drop(std);
        } else {
            std.egress_spec = 9w1;
        }
    }
}

control MyEgress(inout headers hdr,
                 inout metadata meta,
                 inout standard_metadata_t std) {
    apply { }
}

control MyComputeChecksum(inout headers hdr, inout metadata meta) {
    apply { }
}

control MyDeparser(packet_out pkt, in headers hdr) {
    apply { pkt.emit(hdr.ethernet); }
}

V1Switch(MyParser(),
         MyVerifyChecksum(),
         MyIngress(),
         MyEgress(),
         MyComputeChecksum(),
         MyDeparser()) main;
