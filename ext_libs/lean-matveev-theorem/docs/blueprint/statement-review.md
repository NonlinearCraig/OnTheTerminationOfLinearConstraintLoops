# Reviewing the statement: a guide for number theorists

Lean has checked the *proof* of Matveev's theorem in this repository. Lean cannot check that the *statement* means
what a number theorist thinks it means. This page is for a reader who knows linear forms in logarithms and wants to
check that. It needs very little Lean, none of the proof, and about half an hour.

The statement has been compared with its sources before, but only by AI models (`release-review.md`). We know of
no review by an outside person yet. Please report anything, including "I checked it and it is fine", in an
[issue](https://github.com/jcobosmeta/lean-matveev-theorem/issues).

## What to read

One file: [`Matveev/Statement.lean`](../../Matveev/Statement.lean), with two theorems, `matveev` and
`matveev_real`. Optionally also `matveev_real_signed` in [`StatementSigned.lean`](../../Matveev/StatementSigned.lean).
They depend on nothing else in this repository except two constants, `C` and `CReal`, defined just above them. All
the other words in them are Mathlib's.

The source is Y. Bugeaud, M. Mignotte, S. Siksek, *Ann. of Math.* **163** (2006), Theorem 9.4 ("BMS"), which they
deduce from E. M. Matveev, *Izv. Math.* **64**:6 (2000), Corollary 2.3. We compared with the arXiv version of BMS
([math/0403046](https://arxiv.org/abs/math/0403046), §9.1), and with the English text of Matveev's paper. **We have
not compared with the printed version in the Annals.**

A theorem proved in Lean is true whatever the sources say. So the questions are only whether it says the same thing
as BMS, and whether some word in it means something unexpected.

## The statement, part by part

| BMS, Theorem 9.4 | Lean (`matveev`) | To check |
|---|---|---|
| a number field `𝕃` of degree `D` | `[Field K] [NumberField K] (σ : K →+* ℂ)`, `D = Module.finrank ℚ K` | BMS take `𝕃` inside `ℂ` without saying so; here `K` is abstract, and `σ` puts it into `ℂ`. `D` is the degree of `K`, not of `ℚ(α₁, …, αₙ)`. |
| `α₁, …, αₙ ∈ 𝕃` nonzero | `α : Fin n → K`, `hα : ∀ i, α i ≠ 0` | `n ≥ 1` is assumed (`hn`). |
| `b₁, …, bₙ ∈ ℤ` | `b : Fin n → ℤ` | Some `bᵢ` may be `0`. |
| `Aⱼ ≥ D h(αⱼ)` | `logHeight₁ (α i) ≤ A i` | **The main point: `logHeight₁` is `D · h`**, not `h`. See below. |
| `Aⱼ ≥ \|log αⱼ\|`, principal logarithm | `‖Complex.log (σ (α i))‖ ≤ A i` | `Complex.log` has imaginary part in `(−π, π]`; `‖·‖` is the complex modulus. |
| `Aⱼ ≥ 0.16` | `0.16 ≤ A i` | |
| `B = max \|bⱼ\|` | any real `B` with `\|b i\| ≤ B` for all `i` | Follows from BMS, since their bound gets weaker as `B` grows. |
| `Λ = α₁^b₁ ⋯ αₙ^bₙ − 1 ≠ 0` | `∏ i, α i ^ b i ≠ 1` in `K` | Equivalent, because `σ` is injective. |
| `log\|Λ\| > −3·30^(n+4)(n+1)^5.5 D²(1 + log D)(1 + log nB) A₁⋯Aₙ` | `-(C n * D ^ 2 * (1 + log D) * (1 + log (n * B)) * ∏ i, A i) < log ‖σ (∏ i, α i ^ b i) - 1‖` | `C n = 3 * 30 ^ (n + 4) * (n + 1) ^ 5.5`, with real numbers throughout. |
| if `𝕃` is real: `−1.4·30^(n+3) n^4.5 D²(1 + log D)(1 + log B) A₁⋯Aₙ` | `matveev_real`, with `σ : K →+* ℝ` and `σ (α i) > 0` | `1 + log B` instead of `1 + log nB`. `K` needs one real embedding; it need not be totally real. |

## Where it differs from BMS

1. **`B` is any upper bound** for the `|bⱼ|`. Weaker or equal, as above.
2. **`matveev_real` assumes `σ (α i) > 0`.** BMS allow either sign, so `matveev_real` says less.
3. **`matveev_real_signed` allows either sign, and it asks less of the negative ones than BMS.** Its hypothesis is
   `|log |σ αᵢ|| ≤ Aᵢ`. For a negative `αᵢ`, BMS's `|log αᵢ|` (principal branch) is at least `π`. So in that case
   the Lean theorem is a little stronger than BMS's statement. The reason is short: if the product is negative,
   then `|Λ| > 1`; if not, replace each `αᵢ` by `|αᵢ|`, which changes neither the product nor the heights.

## What Lean already checks for you

[`Matveev/StatementCheck.lean`](../../Matveev/StatementCheck.lean) has theorems whose only purpose is to make the
words of the statement concrete. Read what they say; the proofs do not matter.

* **`logHeight₁_eq_finrank_mul`**: `logHeight₁ x = [K : ℚ] · absLogHeight₁ x`. The right-hand side has Mathlib's
  *absolute* height, computed in `ℚ(x)`. If Lean's height were normalized differently, this would fail.
* `logHeight₁_eq_places`: it is the sum of `log⁺ |x|_v` over the places, real ones counted once and complex ones twice.
* `logHeight₁_rat`, `logHeight₁_sqrt_two`, `logHeight₁_root_of_unity`: `log max(|p|, q)` at `p/q`; `(D/2) log 2` at
  a square root of 2; `0` at a root of unity.
* `C_eq`, `CReal_eq`: the constants without real exponents, e.g. `(n+1)^5 · √(n+1)`.
* **`bms`, `bms_real`**: Theorem 9.4 in BMS's own form (absolute height, a maximum, `B = max |bⱼ|`, `Λ ≠ 0` in `ℂ`),
  proved from our statements. So ours say at least as much as these do. You may prefer to read these two.
* `two_three`: an example, a lower bound for `|2^a · 3^b − 1|`.

## Conventions of Lean and Mathlib that could mislead

* `log` in these files is the real logarithm. Mathlib sets `log 0 = 0`. It is applied to `|Λ|`, which is nonzero by
  hypothesis, to `D ≥ 1`, and to `B` and `nB`, which are at least 1 because some `bᵢ ≠ 0`. In `matveev_real_signed` it is
  also applied to `σ αᵢ`, and there `log x` means `log |x|`.
* `α i ^ b i` has an integer exponent, with `x⁻¹` as usual. Mathlib sets `0⁻¹ = 0`, but `α i ≠ 0`.
* `5.5`, `4.5`, `0.16` and `1.4` are exact real numbers, not floating point.
* `(b i : ℝ)`, `(n : ℝ)` are the usual inclusions of `ℤ` and `ℕ` in `ℝ`.

## Questions we would like answered

1. Is the table right, line by line? In particular the height and the branch of the logarithm.
2. Does the **printed** version of BMS, Theorem 9.4, have the same constants and hypotheses as the arXiv version?
3. Are `bms` and `bms_real` fair renderings of the theorem, as you would quote it?
4. Is there a degenerate case (`n = 1`, some `bᵢ = 0`, roots of unity, `αᵢ = 1`) in which the statement says
   something you would not expect?
5. Is the remark about negative `αᵢ` (difference 3) right?
6. Would you state anything differently, so that people can use it?

## What does not need review

Nothing else needs to be believed: not the intermediate theorems, not the notes in this folder, not the older names
in `Matveev/Cited/`. Lean checks that the two theorems follow from its axioms, and
[`MatveevAudit.lean`](../../MatveevAudit.lean) checks on every build that these are only `propext`, `Classical.choice` and
`Quot.sound`. Other proof checkers have repeated the check ([`recheck.md`](recheck.md)). To see the axioms yourself, put this
in a file and run `lake env lean` on it:

```lean
import Matveev.Statement
#print axioms Matveev.matveev
```

The definitions of number field, place, height and logarithm are Mathlib's, at version v4.37.1. They are outside this
repository, but the statement rests on them.
