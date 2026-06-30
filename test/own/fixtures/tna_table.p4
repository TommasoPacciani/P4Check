// TNA control-plane table forwarding: ingress applies an exact-match table on
// the dst MAC; the matched action sets ucast_egress_port. Stresses the table
// apply path + control-plane entry installation (STF `add`) + default action.
// A miss falls through to the default (drop via drop_ctl).

#define __TARGET_TOFINO__ 1
#include <core.p4>
#include <tna.p4>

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
    action set_port(PortId_t port) { ig_tm_md.ucast_egress_port = port; }
    action do_drop() { ig_dprsr_md.drop_ctl = 3w1; }
    table fwd {
        key = { hdr.ethernet.dst_addr : exact; }
        actions = { set_port; do_drop; }
        default_action = do_drop();
    }
    apply { fwd.apply(); }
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
