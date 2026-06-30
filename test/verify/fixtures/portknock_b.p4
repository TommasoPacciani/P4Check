#include <core.p4>
#include <v1model.p4>

// Port knocking, Style B: data plane DETECTS, control plane AUTHORIZES.
//
// The per-source FSM (register + control-plane `knock_fsm`) tracks progress
// exactly as Style A, but it does NOT itself open the gate. On reaching OPEN the
// data plane emits a DIGEST to the controller carrying the source IP; the
// controller reacts by installing a per-source entry into the `allow` table.
// Forwarding is gated SOLELY by `allow`: a hit forwards, a miss drops -- even
// when the data-plane FSM is already OPEN. Authorization is thus a property of
// the control-plane program, not the data plane.
//
// Verification gap this is the forcing function for: safety ("`allow` only ever
// admits sources that completed the knock") is a property of the REACTIVE
// CONTROLLER -- it must install `allow` iff it saw the completion digest. That
// requires the controller expressed as a reactive program in the control-plane
// DSL reacting to a data-plane signal, which is not yet built. Under the action
// abstraction the controller is havoced (any allow entry), so safety is
// (correctly) refuted; proving it needs the reactive-controller slice.

const bit<8>  ST_OPEN  = 3;
const bit<32> DIGEST_RECEIVER = 32w1;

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
    bit<4> idx;
    bit<8> cur_state;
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

    register<bit<8>>(16) knock_state;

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

    // Control-plane-populated authorization. The data plane only READS it; the
    // controller installs a row per source in response to the completion digest.
    action permit() { std.egress_spec = 9w1; }
    table allow {
        key = { hdr.ipv4.srcAddr : exact; }
        actions = { permit; NoAction; }
        default_action = NoAction();
    }

    apply {
        meta.idx = (bit<4>) hdr.ipv4.srcAddr;

        bit<8> s;
        knock_state.read(s, (bit<32>) meta.idx);
        meta.cur_state = s;

        knock_fsm.apply();
        knock_state.write((bit<32>) meta.idx, meta.cur_state);

        // Detection -> notify the controller (out-of-band authorization).
        if (meta.cur_state == ST_OPEN) {
            digest<bit<32>>(DIGEST_RECEIVER, hdr.ipv4.srcAddr);
        }

        // Gate strictly on the control-plane grant: miss => drop, even if OPEN.
        mark_to_drop(std);
        allow.apply();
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
