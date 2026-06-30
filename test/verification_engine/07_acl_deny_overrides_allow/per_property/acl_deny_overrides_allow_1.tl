// Generated one-property split of ../acl_deny_overrides_allow.tl.

deny_match_drops: AG({if (meta.deny_match @ ingress.end == 8w1) then meta.drop @ ingress.end == 8w1})
