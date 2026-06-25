#include <core.p4>
#include <v1model.p4>

// BUGGY variant of latch.p4: the alarm is NOT latched. The data-plane forgets to
// OR in the previous alarm value (`a = meta.is_bad` instead of `a = a |
// meta.is_bad`), so the "alarm" only ever reflects the current packet. The
// sticky-latch properties (G(drop -> X drop) and G(alarm==1 -> X alarm==1)) are
// therefore FALSE whenever the controller's action choice can vary across
// packets — i.e. under the per-epoch SymbolicTable Fresh model, where a bad
// packet followed by a good one drops then forwards. (Under SymbolicTable Fixed
// the frozen choice makes the outcome constant, so the property holds vacuously.)

header ethernet_t {
    bit<48> dstAddr;
    bit<48> srcAddr;
    bit<16> etherType;
}

struct headers {
    ethernet_t ethernet;
}

struct metadata {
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

    register<bit<1>>(1) alarm;

    action mark_bad() { meta.is_bad = 1; }
    action allow()    { meta.is_bad = 0; }

    table classify {
        key     = { hdr.ethernet.srcAddr : ternary; }
        actions = { mark_bad; allow; NoAction; }
        default_action = NoAction();
    }

    apply {
        meta.is_bad = 0;
        classify.apply();

        bit<1> a;
        alarm.read(a, 0);
        a = meta.is_bad;            // BUG: no latch — overwrites instead of OR
        alarm.write(0, a);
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
