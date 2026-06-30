control Worker<T>(inout T x) {
    apply { }
}

control Caller(inout bit<8> x) {
    apply {
        Worker<bit<8>>.apply(x);
    }
}
