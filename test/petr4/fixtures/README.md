# Petr4 checker corpus fixtures

This directory is a verbatim vendored copy of:

`related_work/petr4/examples/checker_tests/{good,bad}`

Source repository: `https://github.com/verified-network-toolchain/petr4.git`
at commit `9508676128a00ec5b23da4139c3c74849f2a8b1c`.

The import contains all files from both source directories, including auxiliary
P4 includes. `good/` supplies positive parser/elaborator fixtures and, where a
sibling `.stf` is present, concrete input/output expectations. `bad/` supplies
programs which must be rejected during parsing or elaboration.

The `e2e-petr4` suite intentionally does not consume Petr4's historical triage
or exclusion lists. Unsupported syntax, architectures, STF directives, or
runtime effects remain red tests until they are modeled faithfully.
