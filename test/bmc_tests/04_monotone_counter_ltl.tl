// LTL specs for 04_monotone_counter.p4 (register: 0 -> 1 -> 2 -> 3 -> 3 ...).
// Exercises the monolithic bounded query (Phase 1).
// Run: cabal run verify-arch -- --bmc-depth N 04_monotone_counter.p4 <this file>

// NOTE: locations use the real control declaration name `I` (the ingress control
// `control I(...)`), not the logical role `ingress`. See the location-matching TODO
// in .plans/active/bmc/plan.md: an unmatched location silently evaluates to false.

// SAFETY, FALSE -- finite-prefix counterexample at step 1 (no lasso needed).
// FAIL at any depth >= 1.
always_zero: LTL(G({meta.count_after @ I.end == 8w0}))

// LIVENESS, FALSE -- needs a lasso (the saturating self-loop at 3).
// UNKNOWN at depth 1, FAIL once a lasso closes (depth >= 4).
eventually_zero: LTL(F({meta.count_after @ I.end == 8w0}))

// SAFETY, TRUE within bound -> UNKNOWN (BMC falsifies; it cannot prove).
saturates: LTL(G({meta.count_before @ I.end == 8w3} -> {meta.count_after @ I.end == 8w3}))
