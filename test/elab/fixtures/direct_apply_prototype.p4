// A control TYPE declaration (a prototype with no body) cannot be directly
// invoked (§sec-direct-invocation): the desugared anonymous instance @Worker()@
// has no implementation to instantiate, which ordinary instantiation rejects.
control Worker(inout bit<8> x);

control Caller(inout bit<8> x) {
    apply {
        Worker.apply(x);
    }
}

control CT(inout bit<8> x);
package Top(CT pipe);
Top(Caller()) main;
