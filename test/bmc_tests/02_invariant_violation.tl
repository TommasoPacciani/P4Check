// False invariant: "never drops" — should be REFUTED (x==42 causes drop)
never_drops: AG({meta.dropped @ ingress.end == 8w0})

// True invariant: "if x!=42 then not dropped"
no_drop_unless_42: AG({hdr.h.x @ ingress.end == 8w42} || {meta.dropped @ ingress.end == 8w0})

// Existential: can we reach a drop? (should find witness with x==42)
can_drop: EX({meta.dropped @ ingress.end == 8w1})
