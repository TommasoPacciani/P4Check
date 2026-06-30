#!/usr/bin/env bash
# End-to-end test for the `checkWarnings` executable.
#
# For each test/warnings/<case>.p4 it runs the checker, normalizes the emitted
# `warning:` lines (the message text, sorted & de-duplicated), and diffs them
# against <case>.expected. Prints PASS/FAIL per case and a final tally; exits
# non-zero if any case fails.
set -u

cd "$(dirname "$0")/../.." || exit 2   # repo root (has p4.cabal)
dir="test/warnings"

pass=0
fail=0

for p4 in "$dir"/*.p4; do
  base="${p4%.p4}"
  name="$(basename "$p4")"
  exp="$base.expected"

  if [ ! -f "$exp" ]; then
    echo "FAIL $name (no .expected file)"
    fail=$((fail + 1))
    continue
  fi

  out="$(cabal run -v0 checkWarnings -- "$p4" 2>/dev/null)"

  # The checker must have actually run the symbolic execution.
  if ! grep -q "Symbolic execution:" <<<"$out"; then
    echo "FAIL $name (checker did not run cleanly)"
    sed 's/^/    /' <<<"$out" | head -n 5
    fail=$((fail + 1))
    continue
  fi
  # All-paths-failed means warnings were lost; the result is not trustworthy.
  if grep -q "All paths failed" <<<"$out"; then
    echo "FAIL $name (all symbolic paths failed)"
    fail=$((fail + 1))
    continue
  fi

  actual="$(sed -n 's/^warning: //p' <<<"$out" | sort -u)"
  want="$(sort -u "$exp")"

  if [ "$actual" == "$want" ]; then
    echo "PASS $name"
    pass=$((pass + 1))
  else
    echo "FAIL $name"
    echo "    --- expected / + actual ---"
    diff <(printf '%s\n' "$want") <(printf '%s\n' "$actual") | sed 's/^/    /'
    fail=$((fail + 1))
  fi
done

echo "------------------------------------------------------------"
echo "PASS=$pass FAIL=$fail"
[ "$fail" -eq 0 ]
