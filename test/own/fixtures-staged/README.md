# Staged e2e fixtures (not yet active)

Fixtures here are **not** scanned by any test suite. The `e2e-own` suite scans
only `test/own/fixtures/`. Move a `.p4` + sibling `.stf` pair up into that
directory to activate it.

## tna_forward (B4a / CP5 — TNA single-pipe forwarding)

End-to-end acceptance test for the TNA `ArchDriver` (`driveTna`): a packet in on
port 0 is forwarded out port 1 (ingress writes `ucast_egress_port`, egress is
pass-through, `drop_ctl` default 0 ⇒ forward).

**Blocked on:** the `p4-typecheck` session modeling the `_` (don't-care /
inferred) type argument. Any TNA program includes the tofino prelude
(`tna.p4` → `tofino1_arch.p4` → `tofino1_base.p4`), whose extern signatures use
`_` (e.g. `RegisterAction(Register<_, _> reg)`); `collectExterns` resolves these
during `buildEnv` and currently fails with `UnknownType "_"` before any packet
runs. Once `_` is modeled, move `tna_forward.p4` and `tna_forward.stf` into
`../fixtures/` and run `cabal test e2e-own`.
