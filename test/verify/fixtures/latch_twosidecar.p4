#include <core.p4>
#include <v1model.p4>

// COI MULTI-PRUNE PROBE. Same provable global-latch property as latch.p4 (driven
// solely by the 1-slot `alarm` at index 0), but the program carries TWO
// independent 16-slot symbolic-index sticky sidecars, `side` and `side2`, neither
// of which the property reads and neither of which feeds `alarm`. Both are outside
// the cone of influence, so a correct cone prunes BOTH from the inductive state.
// Without pruning the persistent state admits loop-free paths far longer than the
// k bound (two independent 16-slot lanes), so the proof would not converge; with
// the cone it reduces to the 1-slot alarm latch and is provable. Sound verdict:
// Proved. Checks that the cone prunes more than one irrelevant register.

header ethernet_t {
    bit<48> dstAddr;
    bit<48> srcAddr;
    bit<16> etherType;
}

struct headers {
    ethernet_t ethernet;
}

struct metadata {
    bit<4> idx;
    bit<4> idx2;
    bit<1> is_bad;
    bit<1> alarm_state;  // snapshot target (global latch value after this packet)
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
    register<bit<1>>(16) side;    // irrelevant sidecar #1
    register<bit<1>>(16) side2;   // irrelevant sidecar #2

    action mark_bad() { meta.is_bad = 1; }
    action allow()    { meta.is_bad = 0; }

    table classify {
        key     = { hdr.ethernet.srcAddr : ternary; }
        actions = { mark_bad; allow; NoAction; }
        default_action = NoAction();
    }

    apply {
        meta.idx    = (bit<4>) hdr.ethernet.srcAddr;
        meta.idx2   = (bit<4>) (hdr.ethernet.srcAddr >> 4);
        meta.is_bad = 0;
        classify.apply();

        // Global latch (index 0) -- this alone drives the property.
        bit<1> a;
        alarm.read(a, 0);
        a = a | meta.is_bad;
        alarm.write(0, a);
        meta.alarm_state = a;

        // Two independent sticky sidecars at symbolic indices, never read by the
        // property and never feeding `alarm` -- both outside the cone.
        bit<1> s;
        side.read(s, (bit<32>) meta.idx);
        s = s | meta.is_bad;
        side.write((bit<32>) meta.idx, s);

        bit<1> s2;
        side2.read(s2, (bit<32>) meta.idx2);
        s2 = s2 | meta.is_bad;
        side2.write((bit<32>) meta.idx2, s2);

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
