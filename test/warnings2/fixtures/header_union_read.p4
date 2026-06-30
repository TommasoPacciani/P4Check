#include <core.p4>
#include <v1model.p4>

// A header_union holds at most one valid member. ip.v4 is only valid on the
// IPv4 path; reading ip.v4.ttl unconditionally is undefined on the IPv6 / no-IP
// paths (where v6 or neither member is set).
// Expected: 'ipv4_t.ttl'.

header ethernet_t { bit<48> dstAddr; bit<48> srcAddr; bit<16> etherType; }
header ipv4_t { bit<8> ttl; bit<32> srcAddr; }
header ipv6_t { bit<8> hopLimit; bit<128> srcAddr; }

header_union ip_t {
    ipv4_t v4;
    ipv6_t v6;
}

struct metadata { }
struct headers {
    ethernet_t ethernet;
    ip_t       ip;
}

parser MyParser(packet_in packet, out headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {
    state start {
        packet.extract(hdr.ethernet);
        transition select(hdr.ethernet.etherType) {
            0x0800: parse_v4;
            0x86dd: parse_v6;
            default: accept;
        }
    }
    state parse_v4 { packet.extract(hdr.ip.v4); transition accept; }
    state parse_v6 { packet.extract(hdr.ip.v6); transition accept; }
}
control MyVerifyChecksum(inout headers hdr, inout metadata meta) { apply { } }
control MyIngress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {
    apply {
        standard_metadata.egress_spec = (bit<9>)hdr.ip.v4.ttl;
    }
}
control MyEgress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) { apply { } }
control MyComputeChecksum(inout headers hdr, inout metadata meta) { apply { } }
control MyDeparser(packet_out packet, in headers hdr) { apply { packet.emit(hdr.ethernet); packet.emit(hdr.ip.v4); packet.emit(hdr.ip.v6); } }
V1Switch(MyParser(), MyVerifyChecksum(), MyIngress(), MyEgress(), MyComputeChecksum(), MyDeparser()) main;
