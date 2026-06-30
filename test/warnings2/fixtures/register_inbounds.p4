#include <core.p4>
#include <v1model.p4>

// register of size 4 accessed only at constant in-bounds indices (0..3).
// Expected: no warnings.

header ethernet_t { bit<48> dstAddr; bit<48> srcAddr; bit<16> etherType; }

struct metadata { }
struct headers { ethernet_t ethernet; }

parser MyParser(packet_in packet, out headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {
    state start { packet.extract(hdr.ethernet); transition accept; }
}
control MyVerifyChecksum(inout headers hdr, inout metadata meta) { apply { } }
control MyIngress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {
    register<bit<8>>(4) myReg;
    apply {
        bit<8> tmp;
        myReg.read(tmp, 0);
        myReg.write(3, tmp);
        standard_metadata.egress_spec = (bit<9>)tmp;
    }
}
control MyEgress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) { apply { } }
control MyComputeChecksum(inout headers hdr, inout metadata meta) { apply { } }
control MyDeparser(packet_out packet, in headers hdr) { apply { packet.emit(hdr.ethernet); } }
V1Switch(MyParser(), MyVerifyChecksum(), MyIngress(), MyEgress(), MyComputeChecksum(), MyDeparser()) main;
