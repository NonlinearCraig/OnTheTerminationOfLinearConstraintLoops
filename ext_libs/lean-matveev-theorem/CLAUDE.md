# Project notes for Claude

Goal: formalize Matveev's lower bound for linear forms in logarithms in Lean 4 + Mathlib.
Strategy and milestones: `docs/ROADMAP.md`. Read it before starting work.

## Rules

- `Matveev/Statement.lean` is the contract. Never weaken or change its statements to make
  a proof go through; if a statement is wrong, stop and discuss it.
- `lake build` must succeed on every commit. `sorry` is allowed only for steps that are
  explicitly planned in the roadmap; never leave `sorry` inside a lemma claimed as done.
- Import specific Mathlib modules, not `import Mathlib` (full import costs ~10 min per file here).
- Prefer Mathlib API (`Height.logHeight₁`, `NumberField.InfinitePlace`, `house`, Siegel's lemma)
  over re-inventing it. `Height.logHeight₁ x` on a number field `K` equals `[K:ℚ] · h(x)`.
- Mathlib is pinned to tag `v4.37.1` (toolchain `leanprover/lean4:v4.37.1`). Bump deliberately.
- Search Mathlib sources under `.lake/packages/mathlib/Mathlib/` with grep to find lemma names.

## Commands

- Build: `lake build`
- Single file: `lake env lean Matveev/Liouville.lean`
- After a Mathlib bump: `lake update && lake exe cache get`
