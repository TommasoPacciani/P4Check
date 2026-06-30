#include <xdp_model.p4>

header h_t {
    bit<8> tag;
}

struct Headers { h_t h; }

parser xp(packet_in pkt, out Headers hdr) {
    state start {
        pkt.extract(hdr.h);
        transition accept;
    }
}

control xs(inout Headers hdr, in xdp_input imd, out xdp_output omd) {
    apply {
        if (hdr.h.tag == 8w0x01) {
            omd.output_action = xdp_action.XDP_TX;
        } else if (hdr.h.tag == 8w0x02) {
            omd.output_action = xdp_action.XDP_REDIRECT;
            omd.output_port = 2;
        } else {
            omd.output_action = xdp_action.XDP_DROP;
        }
    }
}

control xd(in Headers hdr, packet_out pkt) {
    apply {
        pkt.emit(hdr.h);
    }
}

xdp(xp(), xs(), xd()) main;
