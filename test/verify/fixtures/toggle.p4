#include <core.p4>
#include <v1model.p4>

// A 1-bit register that flips every packet (XOR 1). Its carried state is
// PERIOD-2: never monotone, always changing. This is the anti-latch: it makes
// "once 1 stays 1" false and "0 is always followed by 1" true, so it separates
// safety claims that should be proved from those that should be refuted on
// genuinely oscillating state.

header ethernet_t {
    bit<48> dstAddr;
    bit<48> srcAddr;
    bit<16> etherType;
}

struct headers {
    ethernet_t ethernet;
}

struct metadata {
    bit<1> tg;   // toggle value after this packet (snapshot)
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

    register<bit<1>>(1) tog;

    apply {
        bit<1> v;
        tog.read(v, 0);
        v = v ^ 1w1;
        tog.write(0, v);
        meta.tg = v;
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
