#include <core.p4>
#include <v1model.p4>

// A sticky-alarm latch. A controller-owned table decides which packets are
// "bad"; a data-plane register latches an alarm the first time a bad packet is
// seen and never clears it. Once the alarm trips, every subsequent packet is
// dropped. The latch is data-plane only — no action touches the register — so
// its monotonicity holds for *every* controller configuration (the
// control-plane-independent / ByActions verification target).

header ethernet_t {
    bit<48> dstAddr;
    bit<48> srcAddr;
    bit<16> etherType;
}

struct headers {
    ethernet_t ethernet;
}

struct metadata {
    bit<1> is_bad;       // this packet classified bad (set by the table action)
    bit<1> alarm_state;  // latched alarm value after this packet (snapshot target)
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

    register<bit<1>>(1) alarm;   // persistent across packets: the temporal state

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
        a = a | meta.is_bad;        // monotone OR — the latch only ever sets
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
