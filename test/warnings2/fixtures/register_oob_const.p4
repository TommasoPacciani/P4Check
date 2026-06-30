#include <core.p4>
#include <v1model.p4>

// register of size 2 indexed at 9 (read) and 7 (write): both constant
// out-of-bounds accesses.
// Expected: array index out of bounds 'myReg'.

header ethernet_t { bit<48> dstAddr; bit<48> srcAddr; bit<16> etherType; }

struct metadata { }
struct headers { ethernet_t ethernet; }

parser MyParser(packet_in packet, out headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {
    state start { packet.extract(hdr.ethernet); transition accept; }
}
control MyVerifyChecksum(inout headers hdr, inout metadata meta) { apply { } }
control MyIngress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {
    register<bit<8>>(2) myReg;
    apply {
        bit<8> tmp;
        myReg.read(tmp, 9);
        standard_metadata.egress_spec = (bit<9>)tmp;
        myReg.write(7, 0);
    }
}
control MyEgress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) { apply { } }
control MyComputeChecksum(inout headers hdr, inout metadata meta) { apply { } }
control MyDeparser(packet_out packet, in headers hdr) { apply { packet.emit(hdr.ethernet); } }
V1Switch(MyParser(), MyVerifyChecksum(), MyIngress(), MyEgress(), MyComputeChecksum(), MyDeparser()) main;
