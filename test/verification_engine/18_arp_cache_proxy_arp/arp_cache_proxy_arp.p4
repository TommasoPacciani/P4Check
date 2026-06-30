// Case 18: ARP cache / proxy ARP.
//
// The packet header is an abstract event record. The register state stores one
// cache entry, while metadata exposes proposition flags for CTL formulas.

#include <core.p4>
#include <v1model.p4>

typedef bit<32> IpAddr;
typedef bit<48> MacAddr;

const bit<8> FLAG_FALSE = 8w0;
const bit<8> FLAG_TRUE = 8w1;

const bit<9> DEFAULT_PORT = 9w1;
const bit<9> REPLY_PORT = 9w2;
const bit<9> CONTROLLER_PORT = 9w255;

header arp_event_t {
    bit<8> arp_request;
    bit<8> learn_event;
    IpAddr target_ip;
    IpAddr learn_ip;
    MacAddr learn_mac;
}

struct headers {
    arp_event_t event;
}

struct metadata {
    bit<8> arp_request;
    bit<8> cache_hit;
    bit<8> cache_miss;
    bit<8> reply_sent;
    bit<8> controller_sent;
    bit<8> learn_event;
    bit<8> entry_present;
    bit<8> matching_request;
}

register<bit<8>>(1) cache_valid_reg;
register<IpAddr>(1) cache_ip_reg;
register<MacAddr>(1) cache_mac_reg;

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
    bit<8> cache_valid;
    IpAddr cache_ip;
    MacAddr cache_mac;

    apply {
        meta.arp_request = FLAG_FALSE;
        meta.cache_hit = FLAG_FALSE;
        meta.cache_miss = FLAG_FALSE;
        meta.reply_sent = FLAG_FALSE;
        meta.controller_sent = FLAG_FALSE;
        meta.learn_event = FLAG_FALSE;
        meta.entry_present = FLAG_FALSE;
        meta.matching_request = FLAG_FALSE;
        standard_metadata.egress_spec = DEFAULT_PORT;

        cache_valid_reg.read(cache_valid, 0);
        cache_ip_reg.read(cache_ip, 0);
        cache_mac_reg.read(cache_mac, 0);

        if (hdr.event.arp_request == FLAG_TRUE) {
            meta.arp_request = FLAG_TRUE;
        }

        if (hdr.event.learn_event == FLAG_TRUE) {
            meta.learn_event = FLAG_TRUE;
            cache_valid = FLAG_TRUE;
            cache_ip = hdr.event.learn_ip;
            cache_mac = hdr.event.learn_mac;
            cache_valid_reg.write(0, FLAG_TRUE);
            cache_ip_reg.write(0, cache_ip);
            cache_mac_reg.write(0, cache_mac);
        }

        if (cache_valid == FLAG_TRUE) {
            meta.entry_present = FLAG_TRUE;
        }

        if (meta.arp_request == FLAG_TRUE &&
            cache_valid == FLAG_TRUE &&
            hdr.event.target_ip == cache_ip) {
            meta.matching_request = FLAG_TRUE;
            meta.cache_hit = FLAG_TRUE;
            meta.reply_sent = FLAG_TRUE;
            standard_metadata.egress_spec = REPLY_PORT;
        } else if (meta.arp_request == FLAG_TRUE) {
            meta.cache_miss = FLAG_TRUE;
            meta.controller_sent = FLAG_TRUE;
            standard_metadata.egress_spec = CONTROLLER_PORT;
        }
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
