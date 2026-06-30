// Generated one-property split of ../stateful_nat.tl.

allocated_mapping_has_no_conflict: AG(
  {if (meta.mapping_allocated @ ingress.end == 8w1) then meta.mapping_conflict @ ingress.end != 8w1}
)
