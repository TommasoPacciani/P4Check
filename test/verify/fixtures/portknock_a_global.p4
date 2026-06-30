#include <core.p4>
#include <v1model.p4>

// CONFIRMATION PROBE for the lasso/array-recurrence explanation. Identical to
// portknock_a.p4 EXCEPT the FSM register is a single global slot (register(1) at
// constant index 0) instead of a 16-slot per-source array at a symbolic index.
// This is NOT a faithful port-knock (one global FSM, not per-source); it exists
// only to isolate the single variable -- constant-index vs symbolic-index
// register state -- in the automaton-path lasso closure.
//
// Prediction: no-shortcut is REFUTED here (the single stable slot lets the
// accepting lasso close / the state-equality is scalar), whereas the
// symbolic-index portknock_a.p4 returns unknown -- pinning the cause to whole-
// array recurrence in the lasso, not to symbolic-array access per se.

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

    register<bit<8>>(1) knock_state;   // single global slot, constant index 0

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
        bit<8> s;
        knock_state.read(s, 0);
        meta.cur_state = s;

        knock_fsm.apply();

        knock_state.write(0, meta.cur_state);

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
