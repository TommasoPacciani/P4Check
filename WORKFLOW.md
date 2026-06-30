# Workflow

The reference agents follow to run a session, shape a spec, and know when the
build must be green. AGENTS.md's "Working style" is the short form; this is the
detail it points at. Keep the two consistent.

## Session flow

```
plan → compact → explore → implement
```

Plan mode is free-form Q&A: scope, design, goals, requirements, then a mental
model walked through for alignment, then distilled to two files in the planning
repo:

- `goal.md` — the long-term goal, one line.
- `spec.md` — the slices (see *Spec structure*).

The **handoff** is the commit of `goal.md` + `spec.md` in the planning repo. That
commit triggers `session.sh start` (below). Planning happens in the main tree;
code isolation begins at the handoff.

## Spec structure

```
spec.md
  Preamble              1–10 lines: what + why.
  [Grounding facts]     optional (medium/large): facts verified on disk this session.
  [Forks F1..Fn]        optional: design decisions settled with the user.
  Phase 1 [.. Phase 2]  phases only for huge work (see Sizing).
    Slice N             1–6 per phase; ordered, independently implementable.
      part a, b, c …    lettered components; each 1–2 sentences + concrete Haskell
                        (real type sigs / bodies, not prose hand-waving).
      Check (N)         the smallest runnable check for the slice. Authored with
                        the slice; exercised per the build-green rule below.
  Final slice           always a green point: build-green gate + exercise all
                        tests + refresh docs/KB (make agent-docs, knowledge update).
```

A component (lettered part) is a distinct milestone. The spec is living: split,
re-order, or re-cut slices as the codebase teaches us — the slices change, the
flow does not.

## Sizing

| size           | phases | slices         | reference spec                |
|----------------|--------|----------------|-------------------------------|
| small          | 1      | 1              | `entry-ann-priority`          |
| medium / large | 1      | ~3             | `resolved-references`         |
| huge           | 2      | up to ~6 total | `counters-meters-cp-objects`  |

Huge = two *related* specs under one goal, one per phase. Anything that fits in
≤6 slices stays a single (implicit) phase.

## Build-green & test policy

- A **green point** is a slice boundary where (1) the build compiles clean and
  (2) every test authored since the previous green point is exercised and passes.
- The **plan chooses** its green points. The **final slice is always a green
  point** — a project must end green. A plan may declare additional green points
  at chosen slice boundaries.
- Between green points the build may be red and authored tests accumulate
  unexercised. Between lettered **parts** within a slice the build may be red.
- Tests are **written for every slice**, **exercised only at green points**.
- A spec marks its green points explicitly: `## Slice 3 — … [GREEN POINT]`.

## Session = branch + worktree

A worktree is a second checked-out directory backed by the one `.git`, on its own
branch, with its own untracked `dist-newstyle` — so builds across sessions never
clash. It is not a second repo; history is shared.

The branch name derives from `goal.md`: `goal/<slug>`.

### Layout

```
p4check2/                main worktree (branch main)
  .git/                  the one repo
  plans       → ../p4check2-plans            symlink to the standalone planning repo
  worktrees/<slug>/      session worktrees (gitignored)

worktrees/<slug>/        session worktree (branch goal/<slug>)
  dist-newstyle/         its own build cache
  plans       → ../../p4check2-plans         symlink to the same planning repo

../p4check2-plans/       standalone planning repo (no remote): goal.md, spec.md, progress.md, …
```

Planning state lives once, in the standalone `../p4check2-plans` repo, symlinked
into every tree. The `plans` knowledge base indexes that one path.

### Start a session

```
tooling/session.sh start <slug>
```

which runs:

```
git worktree add worktrees/<slug> -b goal/<slug>
ln -s <abs>/p4check2-plans worktrees/<slug>/plans
```

### Build (inside the worktree)

```
cabal build p4-core > /tmp/p4-build.log 2>&1
```

The worktree's own `dist-newstyle` holds the build; the cabal store is shared
across worktrees, so only project code recompiles.

### Merge back

Done by the user, whenever they want. Nothing automated touches `main`. A session
branch persists until the user merges or discards it.

### End a session

```
tooling/session.sh end <slug>
```

which runs:

```
git worktree remove worktrees/<slug>
git worktree prune
```

The branch `goal/<slug>` is kept; delete it once merged.

## One-time setup

Before the flow is usable the repo must be shaped once: create the standalone
`../p4check2-plans` repo and move the planning state into it (re-pointing the
`plans` KB), promote the vendored forks into the shared cabal store, set the
shared `store-dir`, and gitignore `worktrees/` + `plans`. Gitignore and the
lifecycle script are already in place; the rest is the one-time migration.

## Worked example — small (1 slice)

```
# Spec — <feature>

One slice. Build green at the end (the only green point).

## Problem
<1–10 lines, grounded in the real code / the real tool being matched.>

## Slice 1 — <name>   [GREEN POINT]
a. <Module> — <what changes, 1–2 sentences>.
   data Foo = Foo { ... }            -- concrete Haskell
b. <Module> — <what changes>.
   fooBar :: A -> B
c. Call sites — <the sweep>.

Check (1): <smallest runnable check that fails if the logic breaks>
  cabal test <suite> --test-options='-p "<pattern>"' > /tmp/t.log 2>&1

## Out of scope
<adjacent things deliberately not done; name the session that owns them.>
```

## Worked example — huge (2 phases)

```
# Spec — <big goal>

## Preamble
<1–10 lines.>

## Grounding facts (verified on disk this session)
- <fact> (`Module.symbol`)
- ...

## Forks (settled with the user)
- F1 — <decision>.
- F2 — <decision>.

## Phase 1 — <related spec A>

### Slice 1 — <name>
a. ...  (concrete Haskell)
b. ...
Check (1): <authored; exercised at the Phase-1 green point>

### Slice 2 — <name>
a. ... / b. ...
Check (2): <authored>

### Slice 3 — <name>   [GREEN POINT]
a. ...
Check (1–3) exercised here; build green.

## Phase 2 — <related spec B>

### Slice 4 — <name>
...
### Slice 5 — <name>
...

### Slice 6 — Final verification   [GREEN POINT]
1. cabal build <pkg> green.
2. Exercise all authored tests (`-p`-filtered, piped to /tmp).
3. make agent-docs if module headers changed; knowledge update the KBs.
```
