// Minimal TNA single-pipe forwarding program for the B4a (CP5) end-to-end test.
// Ingress forwards every packet to port 1 by writing ucast_egress_port; the
// driver (driveTna) reads it back, re-parses through egress, and emits one copy
// gated by ¬drop (drop_ctl bit 0, default 0 ⇒ forward). Intrinsic-metadata buses
// are arch-seeded by the driver, so the parsers parse only the wire packet.
//
// STAGED: this cannot elaborate until the `p4-typecheck` session models the `_`
// (don't-care / inferred) type argument used in the tofino extern prelude
// (`Register<_,_>`, `Hash<_>`, …) — see that session. Activate by moving this
// file and its sibling .stf into ../fixtures/ (the e2e-own suite scans there).

#include <core.p4>
#include <tna.p4>

header ethernet_h {
    bit<48> dst_addr;
    bit<48> src_addr;
    bit<16> ether_type;
}

struct header_t   { ethernet_h ethernet; }
struct metadata_t { }

parser IgParser(packet_in pkt, out header_t hdr, out metadata_t ig_md) {
    state start {
        pkt.extract(hdr.ethernet);
        transition accept;
    }
}

control Ig(inout header_t hdr, inout metadata_t ig_md,
           in    ingress_intrinsic_metadata_t              ig_intr_md,
           in    ingress_intrinsic_metadata_from_parser_t  ig_prsr_md,
           inout ingress_intrinsic_metadata_for_deparser_t ig_dprsr_md,
           inout ingress_intrinsic_metadata_for_tm_t       ig_tm_md) {
    apply {
        ig_tm_md.ucast_egress_port = 9w1;
    }
}

control IgDep(packet_out pkt, inout header_t hdr, in metadata_t ig_md) {
    apply { pkt.emit(hdr.ethernet); }
}

parser EgParser(packet_in pkt, out header_t hdr, out metadata_t eg_md) {
    state start {
        pkt.extract(hdr.ethernet);
        transition accept;
    }
}

control Eg(inout header_t hdr, inout metadata_t eg_md) {
    apply { }
}

control EgDep(packet_out pkt, inout header_t hdr, in metadata_t eg_md) {
    apply { pkt.emit(hdr.ethernet); }
}

Pipeline(IgParser(), Ig(), IgDep(), EgParser(), Eg(), EgDep()) pipe;

// Trailing @optional pipes omitted (§6.8.1).
Switch(pipe) main;
