// T2NA forwarding: same shape as the TNA forward test but against the Tofino2
// native architecture (t2na.p4). The T2NA Pipeline's trailing GhostT is
// @optional and omitted, so the pipe has the same six leaves driveTna drives.
// (T2NA currently dispatches to the TnaExt cell; the T2naExt delta is B4c.)

#define __TARGET_TOFINO__ 2
#include <core.p4>
#include <t2na.p4>

header ethernet_h { bit<48> dst_addr; bit<48> src_addr; bit<16> ether_type; }
struct header_t   { ethernet_h ethernet; }
struct metadata_t { }

parser IgParser(packet_in pkt, out header_t hdr, out metadata_t ig_md,
                out ingress_intrinsic_metadata_t ig_intr_md) {
    state start { pkt.extract(hdr.ethernet); transition accept; }
}

control Ig(inout header_t hdr, inout metadata_t ig_md,
           in    ingress_intrinsic_metadata_t              ig_intr_md,
           in    ingress_intrinsic_metadata_from_parser_t  ig_prsr_md,
           inout ingress_intrinsic_metadata_for_deparser_t ig_dprsr_md,
           inout ingress_intrinsic_metadata_for_tm_t       ig_tm_md) {
    apply {
        ig_tm_md.ucast_egress_port = hdr.ethernet.dst_addr[8:0];
    }
}

control IgDep(packet_out pkt, inout header_t hdr, in metadata_t ig_md,
              in ingress_intrinsic_metadata_for_deparser_t ig_dprsr_md) {
    apply { pkt.emit(hdr.ethernet); }
}

parser EgParser(packet_in pkt, out header_t hdr, out metadata_t eg_md,
                out egress_intrinsic_metadata_t eg_intr_md) {
    state start { pkt.extract(hdr.ethernet); transition accept; }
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
    apply { pkt.emit(hdr.ethernet); }
}

Pipeline(IgParser(), Ig(), IgDep(), EgParser(), Eg(), EgDep()) pipe;
Switch(pipe) main;
