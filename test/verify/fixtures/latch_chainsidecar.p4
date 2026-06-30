#include <core.p4>
#include <v1model.p4>

// COI BACKWARD-CLOSURE PROBE. The property reads only the global 1-slot `alarm`
// latch, but `alarm` is latched FROM the 16-slot symbolic-index `side` sidecar
// (a = a | side[idx]). So `side` is in the property's cone of influence ONLY via
// the one-step transition dependency alarm <- side, never by a direct read. A
// correct behavioural cone must pull `side` in through backward closure; a naive
// "what does the property read" cone would drop it. Either way the property is a
// genuine absorbing latch (a = a | _ is monotone), so the sound verdict is Proved
// — this fixture checks that backward-closure inclusion of `side` does not break a
// provable proof (no spurious failure from keeping the transitively-relevant
// register), exercising the depsOf/close path of the cone.

header ethernet_t {
    bit<48> dstAddr;
    bit<48> srcAddr;
    bit<16> etherType;
}

struct headers {
    ethernet_t ethernet;
}

struct metadata {
    bit<4> idx;
    bit<1> is_bad;
    bit<1> alarm_state;  // snapshot target (global latch value after this packet)
}

parser MyParser(packet_in pkt,
                out headers hdr,
                inout metadata meta,
                inout standard_metadata_t std) {
    state start {
        pkt.extract(hdr.ethernet);
        transition accept;
    }
}

control MyVerifyChecksum(inout headers hdr, inout metadata meta) {
    apply { }
}

control MyIngress(inout headers hdr,
                  inout metadata meta,
                  inout standard_metadata_t std) {

    register<bit<1>>(1)  alarm;   // GLOBAL latch at index 0 -- drives the property
    register<bit<1>>(16) side;    // per-source sidecar -- alarm latches FROM it

    action mark_bad() { meta.is_bad = 1; }
    action allow()    { meta.is_bad = 0; }

    table classify {
        key     = { hdr.ethernet.srcAddr : ternary; }
        actions = { mark_bad; allow; NoAction; }
        default_action = NoAction();
    }

    apply {
        meta.idx    = (bit<4>) hdr.ethernet.srcAddr;
        meta.is_bad = 0;
        classify.apply();

        // Sidecar: per-slot sticky latch at a SYMBOLIC index.
        bit<1> s;
        side.read(s, (bit<32>) meta.idx);
        s = s | meta.is_bad;
        side.write((bit<32>) meta.idx, s);

        // Global latch latches FROM the sidecar slot -- transitive dependency
        // alarm <- side. Still absorbing (monotone), so the property holds.
        bit<1> a;
        alarm.read(a, 0);
        a = a | s;
        alarm.write(0, a);
        meta.alarm_state = a;

        if (a == 1) {
            mark_to_drop(std);
        } else {
            std.egress_spec = 9w1;
        }
    }
}

control MyEgress(inout headers hdr,
                 inout metadata meta,
                 inout standard_metadata_t std) {
    apply { }
}

control MyComputeChecksum(inout headers hdr, inout metadata meta) {
    apply { }
}

control MyDeparser(packet_out pkt, in headers hdr) {
    apply { pkt.emit(hdr.ethernet); }
}

V1Switch(MyParser(),
         MyVerifyChecksum(),
         MyIngress(),
         MyEgress(),
         MyComputeChecksum(),
         MyDeparser()) main;
