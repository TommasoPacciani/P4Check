# Case 16: Bloom-Filter Membership Tracker

This fixture models a small P4_16 v1model Bloom-filter membership tracker.
Packets carry an abstract event header with insert and query flags. The ingress
pipeline stores Bloom-filter bits in one-entry registers and exposes bit<8>
metadata proposition flags for the CTL specifications.

`insert_item0` sets two Bloom bits for item 0. `insert_item1` sets a different
pair of bits to keep the program shaped like a shared Bloom filter rather than
a single item latch. A `query_item0` event reports `bloom_maybe_present_item0`
exactly when all bits for item 0 are set; otherwise it reports
`definitely_absent_item0`.

Persistent switch state is held in three registers:

- `bloom_bit0_reg[0]` stores Bloom bit 0.
- `bloom_bit1_reg[0]` stores Bloom bit 1.
- `bloom_bit2_reg[0]` stores Bloom bit 2.

The metadata fields observed by the properties are:

- `insert_item0`: the current event inserts item 0.
- `query_item0`: the current event queries item 0.
- `bits_item0_set`: both Bloom bits for item 0 are set.
- `definitely_absent_item0`: an item 0 query observes at least one missing bit.
- `bloom_maybe_present_item0`: an item 0 query observes all item 0 bits set.

The properties in `bloom_filter_membership_tracker.tl` check:

- `AG(insert_item0 -> AF(bits_item0_set))`
- `AG((query_item0 && bits_item0_set) -> bloom_maybe_present_item0)`
- `AG((query_item0 && definitely_absent_item0) -> !bloom_maybe_present_item0)`
- `AG(insert_item0 -> AG(query_item0 -> bloom_maybe_present_item0))`
