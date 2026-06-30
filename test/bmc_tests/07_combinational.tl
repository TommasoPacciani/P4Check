// max >= a and max >= b
max_ge_a: AG({meta.max_val @ ingress.end} >= {hdr.h.a @ ingress.end})
max_ge_b: AG({meta.max_val @ ingress.end} >= {hdr.h.b @ ingress.end})

// max == a or max == b
max_is_input: AG({meta.max_val @ ingress.end == hdr.h.a @ ingress.end} || {meta.max_val @ ingress.end == hdr.h.b @ ingress.end})

// eq==1 implies a==b
eq_correct: AG({meta.eq @ ingress.end == 8w1} -> {hdr.h.a @ ingress.end == hdr.h.b @ ingress.end})

// False: sum is always 0 (refuted for any nonzero inputs)
sum_zero: AG({meta.sum @ ingress.end == 8w0})
