// Generated one-property split of ../register_packet_cache.tl.

insert_event_installs_entry: AG(
  {meta.cache_insert @ ingress.end == 8w1} ->
  AX({meta.cache_entry_present @ ingress.end == 8w1})
)
