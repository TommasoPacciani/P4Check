// AG invariant that is trivially true (always forwards)
trivial_forward: AG({meta.forwarded @ ingress.end == 8w1})

// Existential witness: can we reach forwarded=1? (should find witness)
exists_forward: EX({meta.forwarded @ ingress.end == 8w1})

// False invariant: forwarded is never 0 (should be proved since it's always 1)
never_zero: AG(!({meta.forwarded @ ingress.end == 8w0}))
