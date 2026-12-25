# Contributing

Contributions are welcome. The most useful are:

* **Checking statements.** Lean checks the proofs, but not that a statement says what the paper
  says. If a statement in [`Matveev/Statement.lean`](../Matveev/Statement.lean) or in
  [`Matveev/Cited/`](../Matveev/Cited/) does not match its source, please open an issue.
  [`docs/blueprint/release-review.md`](blueprint/release-review.md) lists what to check first.
* **Prior work we missed**, or results here that would fit in Mathlib.

## Rules for PRs

* Do not change the statements in `Matveev/Statement.lean` or weaken a cited statement to make a
  proof go through. If a statement is wrong, open an issue.
* `lake build` must pass. It includes `MatveevAudit.lean`: it fails on any `sorry`. No new `sorry`s.
* Import specific Mathlib modules, not `import Mathlib`.
* Every `.lean` file uses Lean's module system: it starts with `module`, imports with `public import`, and
  puts its declarations in an `@[expose] public section`. Imports that only the proofs need can be plain
  `import`s. At most 10,000 lines per file. [`docs/palomar.md`](palomar.md) says why.
* Mathlib is pinned to `v4.37.1` (see `lakefile.toml`).
* AI-assisted contributions are fine. Please say so in the PR, as this repository does.

## Building

```sh
lake exe cache get   # download prebuilt Mathlib
lake build
```

CI runs the same build on every push to `main` and on every pull request.

## Credit

Contributors who want to be named are added to the authors in [`CITATION.cff`](../CITATION.cff),
in alphabetical order of family name, so nobody is listed above anyone else. Say so in your PR.

By contributing you agree that your contribution is licensed under the
[Apache License 2.0](../LICENSE).
