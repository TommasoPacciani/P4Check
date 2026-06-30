#include <core.p4>
#include <v1model.p4>

// A stateless ACL: a controller-populated table picks deny (drop) or allow
// (forward) per source. The COUPLING is a data-plane fact independent of which
// entries the controller installs: whenever the deny action is the one applied,
// the packet is dropped. So G(hit@deny -> drop) holds under every control-plane
// model. Exercises the table-hit atom (hit@action) gating a packet outcome.

header ethernet_t {
    bit<48> dstAddr;
    bit<48> srcAddr;
    bit<16> etherType;
}

struct headers {
    ethernet_t ethernet;
}

struct metadata { }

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

    action deny()  { mark_to_drop(std); }
    action allow() { std.egress_spec = 9w1; }

    table acl {
        key     = { hdr.ethernet.srcAddr : ternary; }
        actions = { deny; allow; NoAction; }
        default_action = allow();
    }

    apply {
        acl.apply();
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
