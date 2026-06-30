#include <core.p4>
#include <v1model.p4>

// Port knocking, Style B + TIMEOUT (lease).
//
// As portknock_b.p4 (FSM detect -> digest -> control-plane `allow`), but the
// authorization is LEASED. On completion the data plane records a grant
// timestamp per source; on every subsequent packet it re-checks the lease: an
// `allow` hit forwards only if the grant is still fresh (now - grant <= LEASE),
// otherwise it drops (expired). The control plane is expected to revoke the
// stale `allow` entry on its own clock; the data-plane lease check is the
// belt-and-suspenders enforcement.
//
// Verification gap: combines BOTH unbuilt pieces -- the reactive controller
// program (Style B) AND monotone cross-epoch time (the timed variant). Its
// safety/liveness properties stay red until both slices land.

const bit<8>  ST_OPEN = 3;
const bit<48> LEASE   = 48w1000000;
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

    register<bit<8>>(16)  knock_state;
    register<bit<48>>(16) grant_time;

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

        if (meta.cur_state == ST_OPEN) {
            grant_time.write((bit<32>) meta.idx, std.ingress_global_timestamp);
            digest<bit<32>>(DIGEST_RECEIVER, hdr.ipv4.srcAddr);
        }

        mark_to_drop(std);
        allow.apply();

        // Enforce the lease: a granted source whose lease has elapsed is dropped.
        bit<48> gt;
        grant_time.read(gt, (bit<32>) meta.idx);
        if (std.egress_spec == 9w1 && std.ingress_global_timestamp - gt > LEASE) {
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
