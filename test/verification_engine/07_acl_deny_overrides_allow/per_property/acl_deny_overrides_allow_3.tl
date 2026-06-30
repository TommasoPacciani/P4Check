// Generated one-property split of ../acl_deny_overrides_allow.tl.

forward_has_no_deny_match: AG({if (meta.forward @ ingress.end == 8w1) then meta.deny_match @ ingress.end == 8w0})
