// Case 4: MAC learning with aging.
//
// The program models one learned MAC entry. It learns the first packet source,
// refreshes the entry when that source appears again, advances an idle-age
// counter on idle ticks, and expires the entry after the timeout point.

#include <core.p4>
#include <v1model.p4>

typedef bit<48> macAddr_t;

header mac_event_t {
    macAddr_t src_mac;
    macAddr_t dst_mac;
    bit<8> idle_tick;
}

struct headers {
    mac_event_t event;
}

struct metadata {
    bit<8> mac_entry_live;
    bit<8> idle_timeout;
    bit<8> refresh_seen;
    bit<8> entry_expired;
}

register<bit<8>>(1) entry_live_reg;
register<macAddr_t>(1) learned_mac_reg;
register<bit<8>>(1) idle_age_reg;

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
    bit<8> live;
    macAddr_t learned_mac;
    bit<8> idle_age;

    apply {
        entry_live_reg.read(live, 0);
        learned_mac_reg.read(learned_mac, 0);
        idle_age_reg.read(idle_age, 0);

        meta.mac_entry_live = 0;
        meta.idle_timeout = 0;
        meta.refresh_seen = 0;
        meta.entry_expired = 0;

        if (live == 0) {
            learned_mac = hdr.event.src_mac;
            idle_age = 0;
            live = 1;
            meta.refresh_seen = 1;
        } else if (idle_age == 2) {
            live = 0;
            idle_age = 0;
            meta.entry_expired = 1;
        } else if (hdr.event.src_mac == learned_mac) {
            idle_age = 0;
            meta.refresh_seen = 1;
        } else if (hdr.event.idle_tick == 1) {
            if (idle_age == 0) {
                idle_age = 1;
            } else {
                idle_age = 2;
            }
        }

        if (live == 1) {
            meta.mac_entry_live = 1;
        }

        if (live == 1 && idle_age == 2) {
            meta.idle_timeout = 1;
        }

        entry_live_reg.write(0, live);
        learned_mac_reg.write(0, learned_mac);
        idle_age_reg.write(0, idle_age);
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
