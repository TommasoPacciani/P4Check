#include <core.p4>
#include <v1model.p4>

// All three detectable classes at once:
//  - unconditional read of possibly-invalid ipv4.ttl
//  - constant out-of-bounds header-stack read hdr.stack[7] (size 2)
//  - constant out-of-bounds register access myReg (size 2)
// Expected: 'ipv4_t.ttl' + header stack OOB 'stack' + array index OOB 'myReg'.

header ethernet_t { bit<48> dstAddr; bit<48> srcAddr; bit<16> etherType; }
header ipv4_t { bit<8> ttl; bit<32> srcAddr; }

struct metadata { }
struct headers {
    ethernet_t ethernet;
    ipv4_t     ipv4;
    ipv4_t[2]  stack;
}

parser MyParser(packet_in packet, out headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {
    state start {
        packet.extract(hdr.ethernet);
        transition select(hdr.ethernet.etherType) { 0x800: parse_ipv4; default: accept; }
    }
    state parse_ipv4 { packet.extract(hdr.ipv4); transition accept; }
}
control MyVerifyChecksum(inout headers hdr, inout metadata meta) { apply { } }
control MyIngress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {
    register<bit<8>>(2) myReg;
    apply {
        if (hdr.ipv4.ttl > 0) {
            standard_metadata.egress_spec = 1;
        }
        if (hdr.stack[7].ttl > 0) {
            standard_metadata.egress_spec = 2;
        }
        bit<8> tmp;
        myReg.read(tmp, 5);
        myReg.write(6, tmp);
    }
}
control MyEgress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) { apply { } }
control MyComputeChecksum(inout headers hdr, inout metadata meta) { apply { } }
control MyDeparser(packet_out packet, in headers hdr) { apply { packet.emit(hdr.ethernet); packet.emit(hdr.ipv4); } }
V1Switch(MyParser(), MyVerifyChecksum(), MyIngress(), MyEgress(), MyComputeChecksum(), MyDeparser()) main;
