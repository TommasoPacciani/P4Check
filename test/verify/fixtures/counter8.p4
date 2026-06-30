#include <core.p4>
#include <v1model.p4>

// A saturating per-device packet counter in a register: incremented once per
// packet, clamped at 255. The carried value is monotone non-decreasing and
// saturates (it does NOT wrap). Exercises ARITHMETIC persistent state and the
// saturation boundary (255 -> 255), which is the natural refutation witness for
// any "strictly changes every step" claim.

header ethernet_t {
    bit<48> dstAddr;
    bit<48> srcAddr;
    bit<16> etherType;
}

struct headers {
    ethernet_t ethernet;
}

struct metadata {
    bit<8> c;   // counter value after this packet (snapshot)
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

    register<bit<8>>(1) cnt;

    apply {
        bit<8> v;
        cnt.read(v, 0);
        if (v < 8w255) {
            v = v + 8w1;
        }
        cnt.write(0, v);
        meta.c = v;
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
