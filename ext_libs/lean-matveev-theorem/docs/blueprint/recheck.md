# Independent recheck (2026-12-01)

The proofs of commit `13b58d9` were rechecked on GitHub's CI (Linux) with the proof checkers that ship with
Lean v4.36.0. None of them rejected anything; one gave no verdict.

**Every module.** `leanchecker` replayed all 208 modules `Matveev.*` through Lean's kernel, one process per
module. (A first run, with all the modules in one process, crashed with a segmentation fault; the cause is
not known.)

**The main theorems.** The 53 theorems of `standardOnly` in [`MatveevAudit.lean`](../../MatveevAudit.lean) were
exported with `leanexport`, with everything they depend on, Mathlib included: 900 MB, about 85,000 declarations.
A script confirmed that the 53 theorems are in the file and that its only axioms are `propext`,
`Classical.choice` and `Quot.sound`. Then each checker read that file:

| Checker | Result | Time |
|---|---|---|
| `nanoda` | accepted | 1:40 |
| `con-leche` (verified mode) | accepted | 2:29 |
| `leanchecker-paranoid` | accepted | 4:17 |
| `leanchecker` (Lean's own kernel) | accepted | 4:30 |
| `lean4lean` | accepted | 6:13 |
| `con-ron` (verified mode) | **no verdict**: out of memory (16 GB machine) | – |

With one thread, `con-ron` finished 74,832 of 83,804 checks before its memory use passed 13 GB and it was
stopped. The declaration that comes next in the file is `RS12.check_weights`, a kernel computation on integers of
about 10 million bits, so that is probably where it stops. The other five checked that declaration.

Every checker was first run on a true theorem, which it accepted, and on a planted false proof, which it rejected.
Two facts about the checkers made the script above necessary: all of them accept an empty file, and
`leanchecker`, `leanchecker-paranoid` and `lean4lean` accept a proof by `sorry`.

**Limits.** This checks the proofs, not whether the statements say what the sources say (for that, see
`release-review.md` and `cited-audit.md`). The checkers are not all independent of each other: the two
`leanchecker`s are variants of one tool, and `con-ron` is a port of `con-leche`. The compiled files came from
the build of the same commit, cached by CI. The export covers what the 53 theorems use, not every
declaration of the library.

To repeat the export after `lake build`, with the theorems of your choice after `--`:

```sh
lake env "$(lean --print-prefix)/bin/leanexport" Matveev -- Matveev.matveev Matveev.matveev_real > out.ndjson
"$(lean --print-prefix)/bin/con-leche" out.ndjson
```
