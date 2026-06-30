// State is always 0 or 1 (invariant, should be proved)
bounded_state: AG({meta.state_after @ ingress.end == 8w0} || {meta.state_after @ ingress.end == 8w1})

// After toggling, state flips: if before=0 then after=1 (AG, should be proved)
toggle_0_to_1: AG({meta.state_before @ ingress.end == 8w0} -> {meta.state_after @ ingress.end == 8w1})

// After toggling, state flips: if before=1 then after=0 (AG, should be proved)
toggle_1_to_0: AG({meta.state_before @ ingress.end == 8w1} -> {meta.state_after @ ingress.end == 8w0})

// AX: after any packet, the next packet sees the opposite state
// If current after=1, next before=1 (tests AX with persistent state)
ax_persistence: AG({meta.state_after @ ingress.end == 8w1} -> AX({meta.state_before @ ingress.end == 8w1}))

// False property: state is always 0 (should be refuted after 1 step)
always_zero: AG({meta.state_after @ ingress.end == 8w0})
