#include <core.p4>
#include <v1model.p4>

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
        transition select(hdr.ethernet.etherType) {
            0x800: parse_ipv4;
            default: accept;
        }
    }
    state parse_ipv4 {
        packet.extract(hdr.ipv4);
        packet.extract(hdr.stack[0]);
        packet.extract(hdr.stack[1]);
        transition accept;
    }
}

control MyVerifyChecksum(inout headers hdr, inout metadata meta) { apply { } }

control MyIngress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {
    register<bit<8>>(4) myReg;
    apply {
        // every header read is validity-guarded; every register index is in range
        if (hdr.ethernet.isValid()) {
            standard_metadata.egress_spec = (bit<9>)hdr.ethernet.etherType;
        }
        if (hdr.ipv4.isValid()) {
            standard_metadata.egress_spec = (bit<9>)hdr.ipv4.ttl;
        }
        if (hdr.stack[0].isValid()) {
            standard_metadata.egress_spec = (bit<9>)hdr.stack[0].ttl;
        }
        if (hdr.stack[1].isValid()) {
            standard_metadata.egress_spec = (bit<9>)hdr.stack[1].ttl;
        }

        bit<8> val;
        myReg.read(val, 0);
        myReg.read(val, 3);
        myReg.write(2, val);
    }
}

control MyEgress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) { apply { } }
control MyComputeChecksum(inout headers hdr, inout metadata meta) { apply { } }
control MyDeparser(packet_out packet, in headers hdr) {
    apply {
        packet.emit(hdr.ethernet);
        packet.emit(hdr.ipv4);
        packet.emit(hdr.stack);
    }
}

V1Switch(MyParser(), MyVerifyChecksum(), MyIngress(), MyEgress(), MyComputeChecksum(), MyDeparser()) main;
