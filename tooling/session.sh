#!/usr/bin/env bash
# Session worktree lifecycle. See AGENTS.md ("Working style").
#   session.sh start <slug>   # branch goal/<slug> + worktrees/<slug> + plans & AGENTS.md symlinks
#   session.sh end   <slug>   # remove the worktree (branch is kept)
set -euo pipefail

root="$(git rev-parse --show-toplevel)"
plans="$(cd "$root/.." && pwd)/p4check2-plans"

cmd="${1:-}"
slug="${2:-}"

case "$cmd" in
  start)
    [ -n "$slug" ] || { echo "usage: session.sh start <slug>" >&2; exit 2; }
    git -C "$root" worktree add "worktrees/$slug" -b "goal/$slug"
    ln -s "$plans" "$root/worktrees/$slug/plans"
    ln -s "$root/AGENTS.md" "$root/worktrees/$slug/AGENTS.md"
    echo "session '$slug' -> worktrees/$slug on branch goal/$slug"
    ;;
  end)
    [ -n "$slug" ] || { echo "usage: session.sh end <slug>" >&2; exit 2; }
    git -C "$root" worktree remove "worktrees/$slug"
    git -C "$root" worktree prune
    echo "removed worktrees/$slug (branch goal/$slug kept; delete it once merged)"
    ;;
  *)
    echo "usage: session.sh {start|end} <slug>" >&2
    exit 2
    ;;
esac
