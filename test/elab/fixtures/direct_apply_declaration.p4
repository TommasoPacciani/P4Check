control Worker(inout bit<8> x) {
    apply {
        x = x + 1;
    }
}

control Caller(inout bit<8> x) {
    apply {
        Worker.apply(x);
    }
}
