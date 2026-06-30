#include <core.p4>
#include <v1model.p4>

// SYNTHETIC PROBE for SMT array theory. Identical to latch.p4 in every respect
// EXCEPT the register is now a 16-slot array indexed by a per-source key (the low
// bits of the Ethernet source address) instead of a 1-slot array at constant
// index 0. This isolates exactly one variable -- constant-index vs
// symbolic-index access into the SymArray-backed register carrier -- against a
// program whose properties we already prove at a constant index.
//
// Two properties to bisect Z3's behaviour:
//   * latch_invariant.p4-ltl : G(alarm_state==1 -> drop) -- a SINGLE-epoch
//     invariant (slot-independent, holds by construction). Exercises a symbolic-
//     index array SELECT inside one transition under the k-induction STEP. Ideal
//     verdict: Proved.
//   * latch_drop.p4-ltl : G(drop -> X drop) -- the cross-epoch latch. With a
//     symbolic index it is genuinely FALSE (consecutive packets hit different
//     slots), so the ideal verdict is Refuted; it probes whether Z3 finds the
//     cross-slot counterexample or returns unknown.

header ethernet_t {
    bit<48> dstAddr;
    bit<48> srcAddr;
    bit<16> etherType;
}

struct headers {
    ethernet_t ethernet;
}

struct metadata {
    bit<4> idx;          // per-source register index (low bits of src MAC)
    bit<1> is_bad;
    bit<1> alarm_state;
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

    register<bit<1>>(16) alarm;   // 16-slot array; accessed at a symbolic index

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

        bit<1> a;
        alarm.read(a, (bit<32>) meta.idx);
        a = a | meta.is_bad;
        alarm.write((bit<32>) meta.idx, a);
        meta.alarm_state = a;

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
