#include <core.p4>
#include <tna.p4>

struct header_t { }

struct metadata_t { }

parser IgParser(packet_in pkt, out header_t hdr, out metadata_t ig_md) {
    state start { transition accept; }
}

control Ig(inout header_t hdr, inout metadata_t ig_md) {
    apply { }
}

control IgDep(packet_out pkt, inout header_t hdr, in metadata_t md) {
    apply { }
}

parser EgParser(packet_in pkt, out header_t hdr, out metadata_t eg_md) {
    state start { transition accept; }
}

control Eg(inout header_t hdr, inout metadata_t eg_md) {
    apply { }
}

control EgDep(packet_out pkt, inout header_t hdr, in metadata_t md) {
    apply { }
}

Pipeline(IgParser(), Ig(), IgDep(), EgParser(), Eg(), EgDep()) pipe;

// Switch has one required pipe and three @optional pipes (§6.8.1); omitting the
// trailing optionals is legal and elaborates.
Switch(pipe) main;
