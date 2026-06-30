#include <ubpf_model.p4>

header h_t {
    bit<8> tag;
}

struct Headers { h_t h; }
struct Meta {}

parser p(packet_in pkt, out Headers hdr, inout Meta meta, inout standard_metadata std) {
    state start {
        pkt.extract(hdr.h);
        transition accept;
    }
}

control pipe(inout Headers hdr, inout Meta meta, inout standard_metadata std) {
    apply {
        std.output_port = 1;
        if (hdr.h.tag == 8w0xff) {
            mark_to_drop();
        }
        if (hdr.h.tag == 8w0xee) {
            mark_to_drop();
            mark_to_pass();
        }
    }
}

control d(packet_out pkt, in Headers hdr) {
    apply {
        pkt.emit(hdr.h);
    }
}

ubpf(p(), pipe(), d()) main;
