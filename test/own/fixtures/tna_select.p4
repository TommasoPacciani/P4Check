// TNA parser select: the ingress parser branches on ether_type. 0x0800 ⇒ also
// parse a 4-byte ipv4-stub header and forward by its low byte; anything else ⇒
// forward to port 7. Stresses select(), multi-header extract/emit, and a
// header that is conditionally valid across the deparse/re-parse boundary.

#define __TARGET_TOFINO__ 1
#include <core.p4>
#include <tna.p4>

header ethernet_h { bit<48> dst_addr; bit<48> src_addr; bit<16> ether_type; }
header ipv4_stub_h { bit<8> ver_ihl; bit<8> diffserv; bit<8> ttl; bit<8> nexthop; }
struct header_t   { ethernet_h ethernet; ipv4_stub_h ipv4; }
struct metadata_t { }

parser IgParser(packet_in pkt, out header_t hdr, out metadata_t ig_md,
                out ingress_intrinsic_metadata_t ig_intr_md) {
    state start {
        pkt.extract(hdr.ethernet);
        transition select(hdr.ethernet.ether_type) {
            0x0800: parse_ipv4;
            default: accept;
        }
    }
    state parse_ipv4 { pkt.extract(hdr.ipv4); transition accept; }
}

control Ig(inout header_t hdr, inout metadata_t ig_md,
           in    ingress_intrinsic_metadata_t              ig_intr_md,
           in    ingress_intrinsic_metadata_from_parser_t  ig_prsr_md,
           inout ingress_intrinsic_metadata_for_deparser_t ig_dprsr_md,
           inout ingress_intrinsic_metadata_for_tm_t       ig_tm_md) {
    apply {
        if (hdr.ipv4.isValid()) {
            ig_tm_md.ucast_egress_port = (bit<9>) hdr.ipv4.nexthop;
        } else {
            ig_tm_md.ucast_egress_port = 9w7;
        }
    }
}

control IgDep(packet_out pkt, inout header_t hdr, in metadata_t ig_md,
              in ingress_intrinsic_metadata_for_deparser_t ig_dprsr_md) {
    apply { pkt.emit(hdr.ethernet); pkt.emit(hdr.ipv4); }
}

parser EgParser(packet_in pkt, out header_t hdr, out metadata_t eg_md,
                out egress_intrinsic_metadata_t eg_intr_md) {
    state start {
        pkt.extract(hdr.ethernet);
        transition select(hdr.ethernet.ether_type) {
            0x0800: parse_ipv4;
            default: accept;
        }
    }
    state parse_ipv4 { pkt.extract(hdr.ipv4); transition accept; }
}

control Eg(inout header_t hdr, inout metadata_t eg_md,
           in    egress_intrinsic_metadata_t                 eg_intr_md,
           in    egress_intrinsic_metadata_from_parser_t     eg_prsr_md,
           inout egress_intrinsic_metadata_for_deparser_t    eg_dprsr_md,
           inout egress_intrinsic_metadata_for_output_port_t eg_oport_md) {
    apply { }
}

control EgDep(packet_out pkt, inout header_t hdr, in metadata_t eg_md,
              in egress_intrinsic_metadata_for_deparser_t eg_dprsr_md) {
    apply { pkt.emit(hdr.ethernet); pkt.emit(hdr.ipv4); }
}

Pipeline(IgParser(), Ig(), IgDep(), EgParser(), Eg(), EgDep()) pipe;
Switch(pipe) main;
