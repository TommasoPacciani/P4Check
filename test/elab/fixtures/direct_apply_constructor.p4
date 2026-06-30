// A control requiring a constructor argument cannot be directly invoked
// (§sec-direct-invocation): the desugared anonymous instance @Worker()@ omits
// the required @delta@, which ordinary instantiation arity checking rejects.
control Worker(inout bit<8> x)(bit<8> delta) {
    apply { x = x + delta; }
}

control Caller(inout bit<8> x) {
    apply {
        Worker.apply(x);
    }
}

control CT(inout bit<8> x);
package Top(CT pipe);
Top(Caller()) main;
