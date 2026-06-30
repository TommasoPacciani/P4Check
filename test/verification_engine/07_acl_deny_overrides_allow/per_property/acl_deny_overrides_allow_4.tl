// Generated one-property split of ../acl_deny_overrides_allow.tl.

allow_without_deny_eventually_forwards: AG(
  ({meta.allow_match @ ingress.end == 8w1} && {meta.deny_match @ ingress.end == 8w0}) ->
  AF({meta.forward @ ingress.end == 8w1})
)
