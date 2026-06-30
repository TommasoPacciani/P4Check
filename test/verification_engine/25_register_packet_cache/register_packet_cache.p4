// Case 25: Register-based packet cache.
//
// The packet header is an abstract cache event record. A singleton register
// stores one cached key/response pair, while metadata exposes proposition
// flags for CTL formulas at ingress.end.

#include <core.p4>
#include <v1model.p4>

typedef bit<16> CacheKey;
typedef bit<32> ResponseValue;

const bit<8> FLAG_FALSE = 8w0;
const bit<8> FLAG_TRUE = 8w1;

const bit<9> DEFAULT_PORT = 9w1;
const bit<9> CACHED_RESPONSE_PORT = 9w2;
const bit<9> BACKEND_PORT = 9w3;

header cache_event_t {
    bit<8> cache_lookup;
    bit<8> cache_insert;
    CacheKey lookup_key;
    CacheKey insert_key;
    ResponseValue insert_response;
    ResponseValue response_out;
}

struct headers {
    cache_event_t event;
}

struct metadata {
    bit<8> cache_lookup;
    bit<8> cache_hit;
    bit<8> cache_miss;
    bit<8> cached_response_sent;
    bit<8> backend_forwarded;
    bit<8> cache_insert;
    bit<8> cache_entry_present;
    bit<8> matching_lookup;
    ResponseValue selected_response;
}

register<bit<8>>(1) cache_valid_reg;
register<CacheKey>(1) cache_key_reg;
register<ResponseValue>(1) cache_response_reg;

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
    CacheKey cache_key;
    ResponseValue cache_response;

    apply {
        meta.cache_lookup = FLAG_FALSE;
        meta.cache_hit = FLAG_FALSE;
        meta.cache_miss = FLAG_FALSE;
        meta.cached_response_sent = FLAG_FALSE;
        meta.backend_forwarded = FLAG_FALSE;
        meta.cache_insert = FLAG_FALSE;
        meta.cache_entry_present = FLAG_FALSE;
        meta.matching_lookup = FLAG_FALSE;
        meta.selected_response = 0;
        hdr.event.response_out = 0;
        standard_metadata.egress_spec = DEFAULT_PORT;

        cache_valid_reg.read(cache_valid, 0);
        cache_key_reg.read(cache_key, 0);
        cache_response_reg.read(cache_response, 0);

        if (cache_valid == FLAG_TRUE) {
            meta.cache_entry_present = FLAG_TRUE;
        }

        if (hdr.event.cache_lookup == FLAG_TRUE) {
            meta.cache_lookup = FLAG_TRUE;

            if (cache_valid == FLAG_TRUE &&
                hdr.event.lookup_key == cache_key) {
                meta.matching_lookup = FLAG_TRUE;
                meta.cache_hit = FLAG_TRUE;
                meta.cached_response_sent = FLAG_TRUE;
                meta.selected_response = cache_response;
                hdr.event.response_out = cache_response;
                standard_metadata.egress_spec = CACHED_RESPONSE_PORT;
            } else {
                meta.cache_miss = FLAG_TRUE;
                meta.backend_forwarded = FLAG_TRUE;
                standard_metadata.egress_spec = BACKEND_PORT;
            }
        }

        if (hdr.event.cache_insert == FLAG_TRUE) {
            meta.cache_insert = FLAG_TRUE;
            cache_valid_reg.write(0, FLAG_TRUE);
            cache_key_reg.write(0, hdr.event.insert_key);
            cache_response_reg.write(0, hdr.event.insert_response);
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
