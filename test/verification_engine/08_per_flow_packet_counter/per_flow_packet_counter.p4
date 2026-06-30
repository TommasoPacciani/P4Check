// Case 8: per-flow packet counter.
//
// The fixture keeps a small abstract packet counter for flow f0. Header event
// fields select the flow, accepted-packet event, and reset event. Metadata
// mirrors proposition flags for CTL formulas at ingress.end.

#include <core.p4>
#include <v1model.p4>

header event_t {
    bit<8> flow_id;
    bit<8> accepted;
    bit<8> reset;
}

struct headers {
    event_t event;
}

struct metadata {
    bit<8> pkt_f0_accepted;
    bit<8> counter_f0_increased;
    bit<8> counter_f0_decreased;
    bit<8> counter_f0_nonzero;
    bit<8> counter_f0_reset;
    bit<8> counter_f0_before;
    bit<8> counter_f0_after;
}

register<bit<8>>(1) counter_f0_reg;
register<bit<8>>(1) counter_f0_increased_reg;
register<bit<8>>(1) counter_f0_decreased_reg;

parser ParserImpl(packet_in packet,
                  out headers hdr,
                  inout metadata meta,
                  inout standard_metadata_t standard_metadata) {
    state start {
        packet.extract(hdr.event);
        transition accept;
    }
}

control verifyChecksum(inout headers hdr, inout metadata meta) {
    apply { }
}

control ingress(inout headers hdr,
                inout metadata meta,
                inout standard_metadata_t standard_metadata) {
    bit<8> before;
    bit<8> after;
    bit<8> previous_increased;
    bit<8> previous_decreased;
    bit<8> next_increased;
    bit<8> next_decreased;

    apply {
        counter_f0_reg.read(before, 0);
        counter_f0_increased_reg.read(previous_increased, 0);
        counter_f0_decreased_reg.read(previous_decreased, 0);
        after = before;
        next_increased = 0;
        next_decreased = 0;

        meta.pkt_f0_accepted = 0;
        meta.counter_f0_increased = previous_increased;
        meta.counter_f0_decreased = previous_decreased;
        meta.counter_f0_nonzero = 0;
        meta.counter_f0_reset = 0;
        meta.counter_f0_before = before;

        if (before != 0) {
            meta.counter_f0_nonzero = 1;
        }

        if (hdr.event.flow_id == 0) {
            if (hdr.event.reset == 1) {
                after = 0;
                meta.counter_f0_reset = 1;
            } else if (hdr.event.accepted == 1 && before < 255) {
                meta.pkt_f0_accepted = 1;
                after = before + 1;
            }
        }

        if (after > before) {
            next_increased = 1;
        } else if (after < before) {
            next_decreased = 1;
        }

        counter_f0_reg.write(0, after);
        counter_f0_increased_reg.write(0, next_increased);
        counter_f0_decreased_reg.write(0, next_decreased);
        meta.counter_f0_after = after;
        standard_metadata.egress_spec = 1;
    }
}

control egress(inout headers hdr,
               inout metadata meta,
               inout standard_metadata_t standard_metadata) {
    apply { }
}

control computeChecksum(inout headers hdr, inout metadata meta) {
    apply { }
}

control DeparserImpl(packet_out packet, in headers hdr) {
    apply {
        packet.emit(hdr.event);
    }
}

V1Switch(
    ParserImpl(),
    verifyChecksum(),
    ingress(),
    egress(),
    computeChecksum(),
    DeparserImpl()
) main;
