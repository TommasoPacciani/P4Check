#include <core.p4>
#include <v1model.p4>

// stack has size 2 and is indexed by the (symbolic, 9-bit) ingress port. Most
// ports drive the index out of range, so an OOB read is reachable and yields an
// undefined header whose field read is also undefined.
// Expected: header stack OOB 'stack' + 'ipv4_t.ttl'.

header ethernet_t { bit<48> dstAddr; bit<48> srcAddr; bit<16> etherType; }
header ipv4_t { bit<8> ttl; bit<32> srcAddr; }

struct metadata { }
struct headers {
    ethernet_t ethernet;
    ipv4_t     ipv4;
    ipv4_t[2]  stack;
}

parser MyParser(packet_in packet, out headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {
    state start { packet.extract(hdr.ethernet); transition parse_ipv4; }
    state parse_ipv4 {
        packet.extract(hdr.ipv4);
        packet.extract(hdr.stack[0]);
        packet.extract(hdr.stack[1]);
        transition accept;
    }
}
control MyVerifyChecksum(inout headers hdr, inout metadata meta) { apply { } }
control MyIngress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {
    apply {
        bit<32> i = (bit<32>)standard_metadata.ingress_port;
        if (hdr.stack[i].ttl > 0) {
            standard_metadata.egress_spec = 2;
        }
    }
}
control MyEgress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) { apply { } }
control MyComputeChecksum(inout headers hdr, inout metadata meta) { apply { } }
control MyDeparser(packet_out packet, in headers hdr) { apply { packet.emit(hdr.ethernet); packet.emit(hdr.ipv4); packet.emit(hdr.stack); } }
V1Switch(MyParser(), MyVerifyChecksum(), MyIngress(), MyEgress(), MyComputeChecksum(), MyDeparser()) main;
