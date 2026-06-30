// Mutual exclusion: routed and dropped are never both 1
mutex: AG(!({meta.routed @ ingress.end == 8w1} && {meta.dropped @ ingress.end == 8w1}))

// Coverage: every packet is either routed or dropped
coverage: AG({meta.routed @ ingress.end == 8w1} || {meta.dropped @ ingress.end == 8w1})

// If forward action hits, packet is routed
forward_routes: AG(hit(forward) -> {meta.routed @ ingress.end == 8w1})

// If drop_pkt action hits, packet is dropped
drop_drops: AG(hit(drop_pkt) -> {meta.dropped @ ingress.end == 8w1})

// Existential: can we route? (should find witness when table has forward entry)
can_route: EX({meta.routed @ ingress.end == 8w1})
