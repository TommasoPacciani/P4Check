#include <core.p4>
#include <v1model.p4>

// Header-stack reads are at constant in-bounds indices (0, 1) and guarded by
// isValid().
// Expected: no warnings.

header ethernet_t { bit<48> dstAddr; bit<48> srcAddr; bit<16> etherType; }
header ipv4_t { bit<8> ttl; bit<32> srcAddr; }

struct metadata { }
struct headers {
    ethernet_t ethernet;
    ipv4_t[2]  stack;
}

parser MyParser(packet_in packet, out headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {
    state start { packet.extract(hdr.ethernet); transition parse_stack; }
    state parse_stack {
        packet.extract(hdr.stack[0]);
        packet.extract(hdr.stack[1]);
        transition accept;
    }
}
control MyVerifyChecksum(inout headers hdr, inout metadata meta) { apply { } }
control MyIngress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {
    apply {
        if (hdr.stack[0].isValid()) {
            standard_metadata.egress_spec = (bit<9>)hdr.stack[0].ttl;
        }
        if (hdr.stack[1].isValid()) {
            standard_metadata.egress_spec = (bit<9>)hdr.stack[1].ttl;
        }
    }
}
control MyEgress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) { apply { } }
control MyComputeChecksum(inout headers hdr, inout metadata meta) { apply { } }
control MyDeparser(packet_out packet, in headers hdr) { apply { packet.emit(hdr.ethernet); packet.emit(hdr.stack); } }
V1Switch(MyParser(), MyVerifyChecksum(), MyIngress(), MyEgress(), MyComputeChecksum(), MyDeparser()) main;
