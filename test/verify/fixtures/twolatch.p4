#include <core.p4>
#include <v1model.p4>

// Two independent sticky latches in separate registers. Each latches its own
// classification bit and never clears it (monotone OR). Neither action touches
// either register, so both latches are control-plane-independent and their
// monotonicity holds for every controller. Exercises MULTI-REGISTER persistent
// state (the k-induction carried state is a pair of register arrays).

header ethernet_t {
    bit<48> dstAddr;
    bit<48> srcAddr;
    bit<16> etherType;
}

struct headers {
    ethernet_t ethernet;
}

struct metadata {
    bit<1> b1;   // classified by table t1
    bit<1> b2;   // classified by table t2
    bit<1> s1;   // latched value of latch 1 after this packet (snapshot)
    bit<1> s2;   // latched value of latch 2 after this packet (snapshot)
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

    register<bit<1>>(1) lat1;
    register<bit<1>>(1) lat2;

    action mark1() { meta.b1 = 1; }
    action mark2() { meta.b2 = 1; }

    table t1 {
        key     = { hdr.ethernet.srcAddr : ternary; }
        actions = { mark1; NoAction; }
        default_action = NoAction();
    }
    table t2 {
        key     = { hdr.ethernet.dstAddr : ternary; }
        actions = { mark2; NoAction; }
        default_action = NoAction();
    }

    apply {
        meta.b1 = 0;
        meta.b2 = 0;
        t1.apply();
        t2.apply();

        bit<1> a1;
        lat1.read(a1, 0);
        a1 = a1 | meta.b1;
        lat1.write(0, a1);
        meta.s1 = a1;

        bit<1> a2;
        lat2.read(a2, 0);
        a2 = a2 | meta.b2;
        lat2.write(0, a2);
        meta.s2 = a2;

        std.egress_spec = 9w1;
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
