# The Palomar registry

[Palomar](https://palomar-registry.org) is a public registry of Lean-verified results. **The two main theorems were registered
on 2026-12-24 as [PALOMAR-2026-12-24-000059](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000059)**, version 1: `matveev` and
`matveev_real`, at commit `a4311ea` (Lean and Mathlib v4.36.0). Lean's kernel, `con-ron` and `nanoda` accepted the proof there.
Palomar's review of the statement was made by an AI model, not by a person, and it left no comments.

The update to Lean v4.37.1 (version 0.2.0) is not registered. Since `a4311ea`, the Challenge, the Solution and
`Matveev/Statement.lean` have not changed; some proofs in the library were repaired for the new version.

The rest of this page is the preparation of 2026-12-22, and how to submit a later version. Registration is permanent and
public, and it is the author's decision.

The rules are in Palomar's [CONTRIBUTING.md](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
and [specification](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/docs/specification.md), read on 2026-12-22.
Where this page disagrees with them, they are right.

**The checks dated 2026-12-22 below were made on Lean and Mathlib v4.36.0**, before the update to v4.37.1 (version 0.2.0).
On the updated version only the builds, the audit and Comparator have been run (see below).

## Ready

* **Module system.** Palomar requires every `.lean` file to use Lean's module system and to have at most 10,000
  lines. All of ours do now. The port changed imports, and in two files a `fun_prop` call became an explicit term.
  No statement changed.
* **Challenge and Solution.** [`MatveevChallenge.lean`](../MatveevChallenge.lean) imports only Mathlib and states
  the two theorems, with `sorry` as proofs. [`MatveevSolution.lean`](../MatveevSolution.lean) proves the same
  statements from the library. Both are outside the default build. The names start with `Matveev` because Palomar
  refuses a module whose name also exists in a dependency.
* **[`comparator.json`](../comparator.json)**, with only the three standard axioms.
  `lake comparator` (the version in Lean v4.36.0, in its `bwrap` sandbox) accepted the pair on 2026-12-22: same
  statements, only those axioms, and Lean's kernel accepts the proof. After the update to v4.37.1, `lake comparator`
  of that version accepted the pair again, on 2026-12-23.
* **[`formalization.yaml`](../formalization.yaml)**, complete, with the author's answers of 2026-12-22. It is valid for the
  v0.4 schema.
* **Palomar's preparation step** (`verify_submission.py prepare`, run here on the pushed commit `b01ce67`) found
  no errors and no warnings. It checks the metadata, the licence, the dependencies and the module headers.
  It builds nothing.
* **The audit** now reads the proofs with `import all`, because a plain `import` no longer brings them. It was tested
  with a private `sorry`, a public `sorry`, a private axiom and an incomplete import list. It caught all four.
* **The second proof checker.** Palomar requires that `con-ron` accept the proof, as well as Lean's kernel. On
  2026-12-22 the version that they use (from Lean v4.37.0-rc2), with their options, accepted all 82,108 declarations in
  49 seconds, with a peak of 2.9 GB. Before that day's change to `Matveev/PeriodCheck.lean` it ran out of memory on
  `Matveev.RS12.check_weights`, here and in
  [Palomar's full check](https://github.com/jcobosmeta/lean-matveev-theorem/actions/runs/51097366234) of commit
  `50cc157`. The reason was one division by a very large number for each weight. These quotients are now computed by
  doubling, and the soundness theorem is proved for the new form.
* **Palomar's full check passed** on 2026-12-22, on commit `19d4cc7`, in 20 minutes
  ([run](https://github.com/jcobosmeta/lean-matveev-theorem/actions/runs/51125987425)). It is a prediction: Palomar runs
  its own check on the submitted commit.

## Before registering a later version

* **Palomar's checks on the updated version.** Their preparation step, `con-ron` with their options and their full check
  have not been repeated since the update to v4.37.1. Step 3 of "How to submit" does it.

The Lean version is no longer an obstacle: Palomar guarantees the web page of the statement for v4.37.0 and later (rule
read on 2026-12-22), and for v4.36.0 it is only best effort.

## What the author said (2026-12-22)

There are no other authors, and Javier Cobos del Álamo is the responsible maintainer. Claude Opus 5.5, in Claude Code, did
most of the work, largely autonomously, with the author's guidance. No person with expertise in the subject has reviewed the
statements. The authors of the two papers have not been contacted.

## What was in the registry before

Searched on 2026-12-22, through `https://data.palomar-registry.org/api/v1/results?q=...`, for Matveev, Baker, linear forms
in logarithms, logarithmic forms, Wüstholz, Gelfond, Lindemann, transcendence, Diophantine approximation, Thue,
unit equation and Philippon. The search reads titles and abstracts, so something could have been missed.

* **Nothing on Matveev's theorem**, and no explicit lower bound for linear forms in logarithms. The only result for
  "Matveev" is about another Matveev (Burns–Matveev, Lorentzian geometry).
* The closest is Carlo Perassi's *Baker's theorem on linear forms in logarithms*,
  PALOMAR-2026-12-04-000041. It is qualitative: its abstract says that it states no lower bound. Palomar's reviewers may
  compare the two, and `formalization.yaml` cites it.
* Also by Perassi: the six exponentials theorem (PALOMAR-2026-11-22-000020) and the four exponentials theorem in
  transcendence degree one (PALOMAR-2026-11-28-000054).

This is not a claim of priority. [`related-work.md`](related-work.md) lists explicit bounds proved elsewhere.

## How to submit

1. Merge the branch.
2. Note the full SHA of the commit to submit (`git rev-parse HEAD`). Everything below is about that commit.
3. Run Palomar's check on it: [`palomar-preflight.yml`](../.github/workflows/palomar-preflight.yml), from the Actions tab once
   it is on `main`. It submits nothing. Go on only if the report says `status: pass`. If it fails only for lack of memory
   or time, they say that you may submit anyway.
4. Open <https://submit.palomar-registry.org> and sign in with GitHub. Give the repository
   `jcobosmeta/lean-matveev-theorem`, the commit SHA, the path `comparator.json`, and your relationship to the
   project (responsible author or maintainer). From this moment the repository, the commit and the verification logs are public.
5. Wait for the verification and the AI review. The review is private: Palomar does not publish it unless you register.
6. Read the review. Only then decide whether to register. **Registering is the permanent step**: it publishes the review,
   copies the source to Palomar's archive and gives the result an identifier. Until then you can withdraw.

A later version (for example after a Mathlib update) goes in under the same identifier.

## When the library changes

* A new module needs a line in `Matveev.lean` and an `import all` line in `MatveevAudit.lean`. The build fails without
  the second.
* If `Matveev/Statement.lean` ever changes, the Challenge and the Solution have to change with it.
* To repeat the Comparator check (it needs `bubblewrap`): `lake comparator`.
