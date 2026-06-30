// Monotonicity: counter never decreases (AG, should be proved by induction)
monotone: AG({meta.count_after @ ingress.end} >= {meta.count_before @ ingress.end})

// Upper bound: counter never exceeds 3 (AG, should be proved)
upper_bound: AG(!({meta.count_after @ ingress.end} > 8w3))

// Saturation: once at 3, stays at 3 (nested AG = safety monitor)
saturates: AG({meta.count_before @ ingress.end == 8w3} -> AG({meta.count_before @ ingress.end == 8w3}))

// Reachability: can reach count=3 (EX chain, needs depth>=4)
can_reach_3: EX(EX(EX({meta.count_after @ ingress.end == 8w3})))

// False: counter is always 0 (refuted on first packet)
always_zero: AG({meta.count_after @ ingress.end == 8w0})
