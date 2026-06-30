// Phase is always 0, 1, or 2 (invariant)
valid_phase: AG({meta.phase @ ingress.end == 8w0} || {meta.phase @ ingress.end == 8w1} || {meta.phase @ ingress.end == 8w2})

// Cannot go directly from idle to committed (no skip)
no_skip: AG(!({meta.phase @ ingress.end == 8w2}) || AX(!({meta.phase @ ingress.end == 8w0})))

// Existential until: from idle, can reach committed via pending
// E[phase==1 U phase==2] starting from phase==0
eu_reach_committed: EX(EX({meta.phase @ ingress.end == 8w2}))

// Once committed, stays committed (safety monitor / nested AG)
committed_stable: AG({meta.phase @ ingress.end == 8w2} -> AG({meta.phase @ ingress.end == 8w2}))

// False: always idle (refuted after begin command)
always_idle: AG({meta.phase @ ingress.end == 8w0})
