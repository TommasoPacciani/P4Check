#include <core.p4>
#include <v1model.p4>

// Single-table classifier whose action set includes a drop. Under the per-epoch
// ByActions Fresh control-plane model the controller may pick drop_it, so the
// "never drop" property G(!drop) is FALSE — refuted by a single-epoch
// counterexample. The counterexample synthesis must install a drop_it entry for
// epoch 0 so the concrete replay re-exhibits the drop (regression for the
// epoch-index off-by-one in per-epoch witness synthesis).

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

    action drop_it() { mark_to_drop(std); }
    action fwd()     { std.egress_spec = 9w1; }

    table classify {
        key     = { hdr.ethernet.srcAddr : ternary; }
        actions = { drop_it; fwd; NoAction; }
        default_action = NoAction();
    }

    apply {
        std.egress_spec = 9w1;
        classify.apply();
        hdr.ethernet.etherType = 16w0x0800;
    }
}

control MyEgress(inout headers hdr,
                 inout metadata meta,
                 inout standard_metadata_t std) {
    apply {
        hdr.ethernet.srcAddr = hdr.ethernet.dstAddr;
    }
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
