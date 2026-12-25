# Matveev's theorem in Lean 4

A complete, computer-checked proof of **Matveev's theorem**: an explicit lower bound for linear forms in logarithms
of algebraic numbers (E. M. Matveev, 2000). It is written in [Lean 4](https://lean-lang.org) with
[Mathlib](https://github.com/leanprover-community/mathlib4). Nothing is assumed beyond Lean's three standard axioms,
and there is no `sorry`.

## What the theorem says

A power of 2 is never equal to a power of 3 (apart from `2⁰ = 3⁰ = 1`). But how *close* can they get? `2³ = 8` and `3² = 9`
are close; so are `2⁸ = 256` and `3⁵ = 243`. Is there a limit to how close, as the exponents grow?

There is, and Matveev's theorem computes one. Compare the two powers by their ratio: `256/243 = 2⁸ · 3⁻⁵` is close to 1, and
`2⁸ · 3⁻⁵ − 1 = 13/243` measures how close. In general, take integers `m, n ≥ 1` and let `B` be the larger of the two. Then

> `|2ᵐ · 3⁻ⁿ − 1| > (e·B)^(−C)`, with `C = 1.4 · 30⁵ · 2^4.5 · log 2 · log 3 ≈ 5.9 · 10⁸`,

or, in terms of the difference, `|2ᵐ − 3ⁿ| > 3ⁿ / (e·B)^C`.

This is the case `a = m`, `b = −n` of the Lean theorem [`StatementCheck.two_three`](Matveev/StatementCheck.lean), which allows any
integers `a` and `b` with `2ᵃ · 3ᵇ ≠ 1`. The number `C` is enormous, but it is a definite number,
and that is the point. The theorem does the same for any nonzero algebraic numbers `α₁, …, αₙ` in place of 2 and 3:

> **Theorem** (Matveev; in this form Bugeaud–Mignotte–Siksek, Theorem 9.4). Let `α₁, …, αₙ` be nonzero elements of a number
> field of degree `D` inside `ℂ`, and let `b₁, …, bₙ` be integers with `|bᵢ| ≤ B`. If `Λ = α₁^b₁ ⋯ αₙ^bₙ − 1` is not 0, then
>
> `log |Λ| > −3 · 30ⁿ⁺⁴ · (n+1)^5.5 · D² · (1 + log D) · (1 + log nB) · A₁ ⋯ Aₙ`,
>
> where `Aᵢ ≥ max {D h(αᵢ), |log αᵢ|, 0.16}`, and `h` is the absolute logarithmic height.

For real numbers there is a sharper version, with the constant `1.4 · 30ⁿ⁺³ · n^4.5`.

## Why it matters

Many equations in whole numbers come down to this question: can two products of powers be extremely close without
being equal? A bound like this one turns "there are finitely many solutions" into "every solution is smaller than *this*
number", and then a computer can often finish the search. This is **Baker's method**. Together with the modular
method it is how Bugeaud, Mignotte and Siksek proved that the only perfect powers among the Fibonacci numbers are 0, 1, 8 and 144. Thue equations, S-unit
equations, Catalan's and Pillai's equations and the Skolem problem for recurrences are attacked in the same way. Matveev's
bound is widely used, because its constants are explicit and only exponential in `n`.

A formal proof that needs Matveev's bound can import it from here instead of assuming it.

## What is proved here

* **Matveev's theorem**: [`Matveev.matveev`](Matveev/Statement.lean), and `Matveev.matveev_real` with the sharper real constant
  (`Matveev.matveev_real_signed` allows negative numbers).
* **Baker's theorem**: if logarithms of algebraic numbers are linearly independent over the rationals, they are
  linearly independent, together with 1, over the algebraic numbers (`Matveev.Baker.baker`). Also a lower bound `B^(−C)`
  for a fixed number field, with `C` not computed (`Matveev.Baker.baker_effective`).
* **Consequences in the forms people use**: the additive form of Matveev's bound, the Baker–Wüstholz theorem, and bounds for rational
  numbers, for units (the unit equation), and for powers and `S`-integers ([`docs/RESULTS.md`](docs/RESULTS.md), last table).
* **The tools behind them**, many of them usable on their own: a zero estimate on `𝔾ₐ × 𝔾ₘⁿ`, a Siegel lemma of
  Bombieri–Vaaler type, a lower bound for heights, Minkowski's second theorem in a packing form, interpolation determinants,
  the Rosser–Schoenfeld bound `ψ(n) ≤ 1.03883 n`, and more. [`docs/RESULTS.md`](docs/RESULTS.md) lists them.

Several of these had earlier formal proofs by other people, including six (not public) of the explicit Baker–Wüstholz
bound. [`docs/related-work.md`](docs/related-work.md) gives them credit. We claim no priority for anything.

## Can you trust it?

* **The proof** is checked by Lean. On 2026-12-01 the version of that day, on Lean v4.36.0, was rechecked with five
  proof checkers; a sixth ran out of memory before giving a verdict ([`recheck.md`](docs/blueprint/recheck.md)).
  Every build verifies that there is no `sorry` and no extra axiom ([`MatveevAudit.lean`](MatveevAudit.lean)).
* **Registered on Palomar**, a public registry of Lean-verified results: [PALOMAR-2026-12-24-000059](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000059)
  (commit `a4311ea`, on Lean v4.36.0).
* **The statement** is the part that a person should check: does it say what the literature says? There is a
  [half-hour guide](docs/blueprint/statement-review.md) for number theorists, and it would be very welcome. So far it has been
  compared with the sources only by AI models.
* **How it was made.** The Lean code and the notes were written by an AI model (Anthropic's Claude), under the direction
  of the repository owner, session by session, following Matveev's papers and the other sources below.
* **What turned up on the way**: a missing case in a reduction step of Matveev's §3, which does not affect this theorem
  ([details](docs/blueprint/release-review.md), §4).

## Using it

The project is pinned to Lean and Mathlib `v4.37.1`. Add this to your `lakefile.toml`:

```toml
[[require]]
name = "Matveev"
git = "https://github.com/jcobosmeta/lean-matveev-theorem"
rev = "v0.2.0"
```

(For Lean and Mathlib `v4.36.0`, use `rev = "v0.1.0"`.)

and then, in Lean:

```lean
import Matveev.Statement

open Height

-- The general bound. `logHeight₁ x` is `D · h(x)`.
example {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ) {n : ℕ} (hn : 0 < n) (α : Fin n → K)
    (hα : ∀ i, α i ≠ 0) (b : Fin n → ℤ) (A : Fin n → ℝ)
    (hA : ∀ i, logHeight₁ (α i) ≤ A i ∧ ‖Complex.log (σ (α i))‖ ≤ A i ∧ 0.16 ≤ A i)
    (B : ℝ) (hB : ∀ i, (|b i| : ℝ) ≤ B) (hΛ : ∏ i, α i ^ b i ≠ 1) :=
  Matveev.matveev σ hn α hα b A hA B hB hΛ
```

[`Matveev/StatementCheck.lean`](Matveev/StatementCheck.lean) has a worked example with 2 and 3, and the theorem in the exact form of
Bugeaud–Mignotte–Siksek.

## Finding your way around

| If you want | Read |
|---|---|
| one particular result | [`docs/RESULTS.md`](docs/RESULTS.md) |
| to check the statement | [`docs/blueprint/statement-review.md`](docs/blueprint/statement-review.md) |
| what is proved, piece by piece | [`docs/STATUS.md`](docs/STATUS.md) |
| how the proof goes | [`docs/ROADMAP.md`](docs/ROADMAP.md), [`docs/blueprint/m6c.md`](docs/blueprint/m6c.md) |
| other people's formalizations | [`docs/related-work.md`](docs/related-work.md) |
| a map of all the notes | [`docs/README.md`](docs/README.md) |

## Building

Requires [elan](https://github.com/leanprover/elan).

```sh
lake exe cache get   # download prebuilt Mathlib
lake build
```

The build also runs [`MatveevAudit.lean`](MatveevAudit.lean), which fails if any declaration contains
`sorry` or if the axioms are not the ones claimed above. The proofs of an earlier version were also rechecked, on
2026-12-01, with other proof checkers; see [`recheck.md`](docs/blueprint/recheck.md).
To look for `sorry`s yourself (there are none):

```sh
grep -rnE "^ *sorry" Matveev/
```

`MatveevChallenge.lean`, outside the library, has two on purpose. It states the main theorems without proofs, for
[Comparator](https://github.com/leanprover/comparator) to compare with `MatveevSolution.lean`; see
[`docs/palomar.md`](docs/palomar.md).

## Sources and credits

The mathematics is from the literature below. The Lean proofs follow these sources, except where
a file says the argument is our own. From other Lean projects we took one list of numbers, several theorem
statements and three definitions, all listed under "Taken from other Lean projects" below. The proofs are this project's.

* E. M. Matveev, *An explicit lower bound for a homogeneous rational linear form in the logarithms
  of algebraic numbers. II*, Izv. Math. **64**:6 (2000), 1217–1269 ([M]), and part I, Izv. Math.
  **62** (1998), 723–772.
* Y. Bugeaud, M. Mignotte, S. Siksek, *Classical and modular approaches to exponential Diophantine
  equations I*, Ann. of Math. **163** (2006), Theorem 9.4: the multiplicative form used in
  `Matveev/Statement.lean`.
* A. Baker, *Transcendental Number Theory*, Cambridge University Press (1975), Chapters 2–3.
* G. Wüstholz, *A new approach to Baker's theorem on linear forms in logarithms III* (1988): the
  zero estimate behind [M] Prop. 19.2. We did not have this paper. Our proof of Prop. 19.2 follows the general method of
  D. Masser and G. Wüstholz and of P. Philippon (the component that stalls, its stabilizer, the multiplicity count).
* The results in `Matveev/Cited/` name their own sources: part I (Lemmas 5.1, 6.2 and 9.1 there; [M]
  says that the second is stated by Yu with reference to a letter of Masser),
  Matveev's earlier papers, Rosser–Schoenfeld (the constant in [M] (8.2)), Cassels and Blichfeldt,
  Lang's *Algebra* (Kummer theory).
* T. W. Anderson, *The integral of a symmetric unimodal function over a symmetric convex set and
  some probability inequalities*, Proc. Amer. Math. Soc. **6** (1955), 170–176: the inequality of
  which `volume_mono_ray` in `Matveev/SectionVolume.lean` is a case.
* E. Bombieri, J. Vaaler, *On Siegel's lemma*, Invent. Math. **73** (1983): the type of result that
  [M] Lemma 13.1 is. Our proof (`docs/blueprint/siegel-131.md`) was written without consulting it.
* H. Robbins, *A remark on Stirling's formula*, Amer. Math. Monthly **62** (1955): the bound used
  in `Matveev/SmallCircleIneq.lean`.
* Related formalizations, most of them earlier than ours: [`docs/related-work.md`](docs/related-work.md).
  Among them, M. Karatarakis and F. Wiedijk, *A formalization of the Gelfond–Schneider theorem*,
  arXiv:2603.24823 (2026): we read the paper and the
  declaration headers of three of its files (see `docs/ROADMAP.md` §4); no code was taken.
* Built on [Mathlib](https://github.com/leanprover-community/mathlib4), whose height, number field,
  lattice and complex-analysis libraries do much of the work.

### Taken from other Lean projects

All three are under the Apache License 2.0. None of this is in the statement of the main theorem.

* **[teorth/IEANTN](https://github.com/teorth/IEANTN)** (Akula and PNT+ contributors): the list of weights in
  `Matveev/RS12Weights.lean`, for the Rosser–Schoenfeld bound; the file has the notice. The strategy of that proof is
  theirs too (`docs/blueprint/rosser-schoenfeld.md`).
* **[Tau Ceti](https://github.com/TauCetiProject/TauCeti) and its
  [roadmap](https://github.com/TauCetiProject/TauCetiRoadmap)**: the statements of `matveev_additive`
  (`Matveev/AdditiveForm.lean`) and of `prime_lower_bound`, `two_pow_lower_bound`, `unit_lower_bound` and
  `matveev_lower_bound_rat_const` (`Matveev/Consequences.lean`), the form of `matveev_rat`, and the definition
  `matveevConstantUpper` (both also there).
* **[Lean eval](https://github.com/leanprover/lean-eval)** (problem submitted by Ralf Stephan): the statement of
  `bakerWustholz` and the definitions `BakerWustholz.C` and `BakerWustholz.modifiedHeight` (`Matveev/BakerWustholz.lean`).

## Used by

* F. Tariolle, *Lean Proofs of Two Generalizations of the Brocard–Ramanujan Conjecture*,
  [arXiv:2612.33466](https://arxiv.org/abs/2612.33466) ([code](https://github.com/Tariolle/kihel-luca)): adapts the
  factorial-sum identities (`Matveev/PsiRecurrence.lean`) and the packed check (`Matveev/PackedCheck.lean`).
* W. Nilsson, *One jump for powers of two and three in additive arithmetic*, draft manuscript with Lean proofs
  ([code](https://github.com/WillyNilsson/two-powers-one-jump)): imports v0.1.0 and uses `Matveev.matveev_rat'`.
* Z. Neroli, *The Bays conjecture*, paper with Lean proofs
  ([code](https://github.com/Nero-17/Some-conjectures/tree/main/The%20Bays%20conjecture/Lean)): includes 24 of the
  files here, unchanged, for Baker's theorem.
* yeqkalx, a Lean project on Erdős problem 124 ([code](https://github.com/yeqkalx/jsp-000131-lean)): includes a port of
  this library to Lean and Mathlib `v4.37.0`, and uses the bound for two logarithms.
* lefttosolve2/open-math-agents, a proof for MathOverflow question 151684
  ([code](https://github.com/lefttosolve2/open-math-agents/blob/HEAD/proofs/mo-151684.lean)): adapts
  `Matveev.Baker.baker`.

Cited, without importing the code, by:

* [blakestone-x/math](https://github.com/blakestone-x/math/tree/main/Combinatorial-Games/Riis-Lean-Actual-Adaptive-Q2-Conditional-Reduction-1432),
  notes on Riis's coin race, citing `Matveev.matveev_rat'`.
* [combinatah/erdos686-prym-arithmetic](https://github.com/combinatah/erdos686-prym-arithmetic), manuscripts on Erdős
  problem 686.
* [ddanila/lefttosolve](https://github.com/ddanila/lefttosolve/tree/main/problems/a272615), notes on the OEIS sequence
  [A272615](https://oeis.org/A272615), which rely on `Matveev.matveev_rat'`.

We have not checked the proofs in these projects. If you use this one, open an issue or a pull request to be added.

## Citing

Citation data is in [CITATION.cff](CITATION.cff). The theorem is Matveev's, so cite the paper too.

## Contact and contributing

Corrections to the statements and pointers to related formalizations
are welcome, through [issues](https://github.com/jcobosmeta/lean-matveev-theorem/issues) or pull
requests. The rules are in [CONTRIBUTING.md](docs/CONTRIBUTING.md).

## License

Released under the [Apache License 2.0](LICENSE), the same license as
Mathlib: you may use, modify and redistribute this work, including commercially, provided you
keep the copyright and license notice and mark the files you changed.
