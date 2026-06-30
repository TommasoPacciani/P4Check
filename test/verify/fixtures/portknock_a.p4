#include <core.p4>
#include <v1model.p4>

// Port knocking, Style A: a self-contained data-plane FSM.
//
// Per-source knock progress lives in a register array, indexed by the low bits
// of the source IP (a degenerate hash -- collisions are real, and per-source
// isolation is therefore only as good as the hash). The KNOCK SEQUENCE is NOT in
// the data plane: it is the set of entries the control plane installs into the
// `knock_fsm` transition table, keyed by (current_state, knocked_port). The data
// plane advances state and gates forwarding entirely on the register state:
// OPEN (state 3) forwards, everything else drops.
//
// Because the transition relation is control-plane data, the safety property
// "the gate never opens without the full sequence" is CONTROL-PLANE-DEPENDENT:
// true only for the legitimate entries, refuted for an adversarial controller
// (e.g. one that installs (0,*) -> advance(3)). Under the action abstraction
// (ByActions) that adversary is admitted, so the property is correctly refuted;
// proving it requires pinning the control plane to the real knock (ByEntries).
//
// Fixture simplification: the parser unconditionally extracts eth/ipv4/udp (every
// packet is treated as a knock probe); real deployments select on
// etherType/protocol and reset on non-knock traffic.

const bit<8> ST_OPEN = 3;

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
    bit<4> idx;        // per-source register index (low bits of src IP)
    bit<8> cur_state;  // FSM state: pre-transition on table key, post on write/gate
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

    // Control-plane-installed transition: advance(next) on a correct knock.
    action advance(bit<8> next_state) { meta.cur_state = next_state; }
    // Hard reset on any non-matching packet (the default).
    action reset_fsm() { meta.cur_state = 0; }

    table knock_fsm {
        key = {
            meta.cur_state    : exact;
            hdr.udp.dstPort   : exact;
        }
        actions = { advance; reset_fsm; }
        default_action = reset_fsm();
    }

    apply {
        meta.idx = (bit<4>) hdr.ipv4.srcAddr;

        bit<8> s;
        knock_state.read(s, (bit<32>) meta.idx);
        meta.cur_state = s;            // pre-transition state -> table key

        knock_fsm.apply();             // sets meta.cur_state to the post state

        knock_state.write((bit<32>) meta.idx, meta.cur_state);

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
