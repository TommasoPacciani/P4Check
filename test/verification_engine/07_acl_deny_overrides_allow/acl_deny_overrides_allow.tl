// CTL properties for acl_deny_overrides_allow.p4.

deny_match_drops: AG({if (meta.deny_match @ ingress.end == 8w1) then meta.drop @ ingress.end == 8w1})

deny_overrides_allow: AG({if (meta.deny_match @ ingress.end == 8w1 && meta.allow_match @ ingress.end == 8w1) then meta.drop @ ingress.end == 8w1})

forward_has_no_deny_match: AG({if (meta.forward @ ingress.end == 8w1) then meta.deny_match @ ingress.end == 8w0})

allow_without_deny_eventually_forwards: AG(
  ({meta.allow_match @ ingress.end == 8w1} && {meta.deny_match @ ingress.end == 8w0}) ->
  AF({meta.forward @ ingress.end == 8w1})
)
