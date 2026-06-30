#include <core.p4>
#include <v1model.p4>

// Port knocking, Style A + TIMEOUT.
//
// As portknock_a.p4 (self-contained per-source FSM, control-plane-defined
// `knock_fsm`), but knock progress and the open grant EXPIRE. A second register
// stores the last-seen timestamp per source; if more than WINDOW has elapsed
// since the previous packet from that source, the state is rolled back to closed
// (0) before the transition is applied. So "open" is no longer absorbing -- it
// holds only UNTIL expiry.
//
// Verification gap this is the forcing function for: the property becomes an
// Until ("open U expired"), and soundness needs the per-epoch ingress timestamp
// to be MONOTONE across the trace (t_{i+1} >= t_i) -- a cross-epoch input
// constraint the harness does not yet add. Writable and faithful now; its
// timed property stays red until monotone-time trace support exists.

const bit<8>  ST_OPEN = 3;
const bit<48> WINDOW  = 48w1000000;

header ethernet_t {
    bit<48> dstAddr;
    bit<48> srcAddr;
    bit<16> etherType;
}

header ipv4_t {
    bit<4>  version;
    bit<4>  ihl;
    bit<8>  diffserv;
    bit<16> totalLen;
    bit<16> identification;
    bit<3>  flags;
    bit<13> fragOffset;
    bit<8>  ttl;
    bit<8>  protocol;
    bit<16> hdrChecksum;
    bit<32> srcAddr;
    bit<32> dstAddr;
}

header udp_t {
    bit<16> srcPort;
    bit<16> dstPort;
    bit<16> length;
    bit<16> checksum;
}

struct headers {
    ethernet_t ethernet;
    ipv4_t     ipv4;
    udp_t      udp;
}

struct metadata {
    bit<4>  idx;
    bit<8>  cur_state;
    bit<1>  expired;
}

parser MyParser(packet_in pkt,
                out headers hdr,
                inout metadata meta,
                inout standard_metadata_t std) {
    state start {
        pkt.extract(hdr.ethernet);
        pkt.extract(hdr.ipv4);
        pkt.extract(hdr.udp);
        transition accept;
    }
}

control MyVerifyChecksum(inout headers hdr, inout metadata meta) { apply { } }

control MyIngress(inout headers hdr,
                  inout metadata meta,
                  inout standard_metadata_t std) {

    register<bit<8>>(16)  knock_state;
    register<bit<48>>(16) last_seen;

    action advance(bit<8> next_state) { meta.cur_state = next_state; }
    action reset_fsm() { meta.cur_state = 0; }

    table knock_fsm {
        key = {
            meta.cur_state  : exact;
            hdr.udp.dstPort : exact;
        }
        actions = { advance; reset_fsm; }
        default_action = reset_fsm();
    }

    apply {
        meta.idx = (bit<4>) hdr.ipv4.srcAddr;

        bit<8>  s;
        bit<48> last;
        knock_state.read(s, (bit<32>) meta.idx);
        last_seen.read(last, (bit<32>) meta.idx);

        // Expire partial progress / open grant if the window has elapsed.
        meta.expired = (std.ingress_global_timestamp - last > WINDOW) ? 1w1 : 1w0;
        if (meta.expired == 1) {
            s = 0;
        }
        meta.cur_state = s;

        knock_fsm.apply();

        knock_state.write((bit<32>) meta.idx, meta.cur_state);
        last_seen.write((bit<32>) meta.idx, std.ingress_global_timestamp);

        if (meta.cur_state == ST_OPEN) {
            std.egress_spec = 9w1;
        } else {
            mark_to_drop(std);
        }
    }
}

control MyEgress(inout headers hdr,
                 inout metadata meta,
                 inout standard_metadata_t std) { apply { } }

control MyComputeChecksum(inout headers hdr, inout metadata meta) { apply { } }

control MyDeparser(packet_out pkt, in headers hdr) {
    apply {
        pkt.emit(hdr.ethernet);
        pkt.emit(hdr.ipv4);
        pkt.emit(hdr.udp);
    }
}

V1Switch(MyParser(),
         MyVerifyChecksum(),
         MyIngress(),
         MyEgress(),
         MyComputeChecksum(),
         MyDeparser()) main;
