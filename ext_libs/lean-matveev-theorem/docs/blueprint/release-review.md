# Pre-release review (2026-11-28)

> **Written on 2026-11-28, when 10 results were still cited.** None is since 2026-12-01: the theorems depend only on Lean's
> standard axioms. What is said below about the contract, its sources and the missing case in [M] §3 still applies.

Done before making the repository public. It has three parts: does the repository contain
material owned by others, is everything we used credited, and do the Lean statements say what the
human-language sources say? It complements `cited-audit.md`, which covers the 10 cited results
one by one. This review read them again independently and reached the same verdicts. Seven of those ten have
been proved since (§5), so the number 10 below is historical. Since 2026-11-30 `MatveevAudit.lean`
checks the `sorry`s and the axioms on every build.

The review was done by the same AI model that wrote the code. That limits its value. An
independent reader (a human, or a different model) should repeat part 3 in particular.

## 1. Material owned by others

* **One third-party item: the list of weights** in `Matveev/RS12Weights.lean`, added 2026-11-30 from
  teorth/IEANTN (Apache-2.0), with its notice.
* **Added 2026-12-01, after this review:** statements and three definitions from Tau Ceti, its roadmap and Lean eval (all
  Apache-2.0), in `Matveev/AdditiveForm.lean`, `Matveev/Consequences.lean` and `Matveev/BakerWustholz.lean`. The proofs are
  ours. The list is in the README, "Taken from other Lean projects".
* **No other third-party code found, as of 2026-11-30.** *Corrected 2026-11-30:* an earlier version said that no source
  files from other repositories were fetched. That was wrong; it rested on an incomplete search of
  the session transcripts. On 2026-11-24 a session listed the Gelfond–Schneider directory of the
  Karatarakis fork and read the declaration headers (the `theorem`/`lemma`/`def` lines, not the
  proofs) of `AnalyticPart.lean`, `MainHol.lean` and `MainAnalyticBounds.lean`. A subagent that
  wrote `Matveev/OrderOfVanishing.lean` was allowed to fetch `AnalyticPart.lean` and adapt its
  ideas; its transcript shows that it searched only Mathlib, and the file consists of wrappers
  around Mathlib lemmas. No declaration name is shared with those headers, apart from a one-letter
  `S`. The transcripts were searched for `gh api`, `curl`, `wget`, `git clone` and web fetches.
  On 2026-11-30 the statements around `1.03883` in four files of PrimeNumberTheoremAnd were
  read, to see whether the Rosser–Schoenfeld bound is proved there (it is a `sorry`), and then the
  statement, metadata, README, weights and module statements of its proof in teorth/IEANTN
  (`RosserSchoenfeld1962.v1`). The README of
  `kyleglsn22-spec/open-problems-lab` was read on 2026-11-28; our "Citing" and "Contact" sections
  followed its wording closely and were rewritten on 2026-11-30. Papers and lecture notes were also
  fetched (arXiv, mathnet.ru, a copy of Baker's book, Evertse's
  notes). Mathlib is a dependency, not vendored.
* **No PDFs or scans.** No paper or book files are tracked, now or anywhere in the git history. The PDFs were read locally and never
  committed.
* **Transcriptions.** `pdf-transcriptions.md` and the blueprint notes restate theorem statements
  and formulas from [M], Baker's book and BMS, with our own wording and notation, interleaved with
  our own analysis. They contain no long verbatim prose. Restating statements and formulas with a
  citation is standard practice for formalization blueprints. This is not legal advice. The
  longest near-verbatim item is the statement of Baker's Theorem 3.1 quoted at the top of
  `baker-ch3.md`, which is a single theorem statement.

## 2. Credit

* `README.md` now has a "Sources and credits" section: [M] (parts I and II), BMS, Baker, Wüstholz,
  the sources of the cited results, Robbins, Karatarakis–Wiedijk (related work) and Mathlib.
* Every cited `sorry` names its source in its docstring (`Matveev/Cited/*.lean`).
* Proofs that are our own, rather than from a source, are marked as such: (16.3)
  (`small-circle.md`), since 2026-11-30 the volume bound of §10 (`SectionVolume.lean`, a case of
  Anderson's inequality), Lemma 14.1 (`DiscHeight.lean`) and Lemma 13.1 (`siegel-131.md`), for which
  no novelty is claimed, and the way around the §3 gap (`m6c.md` 7b6). Lemma 7 of Baker's Chapter 2
  is replaced by coefficient extraction (`Matveev/Baker/Extraction.lean`).
* *Corrected 2026-11-30, after reading [1]* (Matveev's part I, which we did not have before): the
  README called our proofs of Lemmas 14.1 and 16.1 our own "since [M] gives none". [1] proves both.
  Our proof of Lemma 14.1 is essentially the one in [1] (Lemma 6.2); that of (16.3) is different. Both
  were found without it. The attribution of Lemma 14.1 to Masser was also inaccurate. Details are in
  `cited-audit.md`.
* The README says that the code was written by an AI model under the owner's direction.

## 3. Do the statements say the right thing?

`#print axioms` (2026-11-28):

| Theorem | Axioms |
|---|---|
| `Matveev.Baker.baker`, `Matveev.Baker.baker_effective` | `propext`, `Classical.choice`, `Quot.sound` |
| `Matveev.blichfeldt_count`, `Matveev.lemma161_small_circle` | the same |
| `Matveev.matveev`, `Matveev.matveev_real` | the same plus `sorryAx` (the 10 cited results) |

### The contract, `Matveev/Statement.lean`

Checked against BMS Theorem 9.4: `log|Λ| > −3·30^{n+4}(n+1)^{5.5} D²(1 + log D)(1 + log nB) A₁⋯Aₙ`,
and in the real case `−1.4·30^{n+3} n^{4.5} D²(1 + log D)(1 + log B) A₁⋯Aₙ`.

* **Height normalization** (the point where a mistake would make the theorem false). Mathlib's
  `logHeight₁` on a number field is `Σ_v log⁺|x|_v` over the infinite places with multiplicity
  (`InfinitePlace.mult`: 1 real, 2 complex) and the normalized finite places
  (`Mathlib/NumberTheory/Height/NumberField.lean`, `instAdmissibleAbsValues`). That is `D·h(x)`,
  the quantity in `A_j ≥ max{D h(α_j), |log α_j|, 0.16}`. If it were the absolute height `h`, the
  hypothesis would be weaker and the theorem stronger than BMS, possibly false. It is not.
* `|log α_j|` is the principal branch, which has the smallest modulus, so this is the strongest
  admissible hypothesis.
* `Λ ≠ 0` is stated as `∏ α_i^{b_i} ≠ 1` in `K`. That is equivalent, because `σ` is injective.
* `B ≥ max|b_i|` instead of `B = max|b_i|`. That only weakens the conclusion.
* `D = [K:ℚ]` for any number field `K` containing the `α_i`, as in BMS.
* **Real case.** It is stated for a real embedding with `σα_i > 0`. That is stronger than needed
  (BMS allow any signs "if L is real"), so it is a weaker theorem, and the docstring says so.
* Constants, the strict inequality and `n ≥ 1` all match BMS.

Verdict: the contract is a faithful statement of BMS Theorem 9.4, slightly weakened in the two
documented ways.

### The two Baker theorems (`sorry`-free)

* `baker` is Baker, *TNT*, Theorem 2.1: `α_i` algebraic, `exp ℓ_i = α_i`, the `ℓ_i` linearly
  independent over `ℚ`, and `β₀ + Σβ_iℓ_i = 0` with algebraic `β` imply that all `β = 0`. ✅
* `baker_effective` is a **weaker, fixed-field form** of *TNT* Theorem 3.1. ⚠ Corrected after
  the independent review (§5). The size convention (common denominator `δ ≤ B`, houses
  `|δβ| ≤ B`, instead of heights) changes `C` only by a factor. But the Lean `C` exists for each
  fixed `K, σ, α, ℓ`. Baker's `C` is uniform over all `β` of degree at most `d` (and all `α` of
  bounded degree and height), and it is effectively computable. The Lean statement gives
  neither. For example, `β = √p` for all primes `p` needs a different field, and so possibly a
  different `C`, for each `p`. An honest name is "a fixed-field lower bound of the shape
  `B^{−C}`".

### The 10 cited results

Each statement was read for whether it could be false, which would make the main theorem
vacuous. The edge cases checked were empty index sets, `0⁻¹ = 0`, branches of the logarithm and
the normalizations. Brief reasons follow; details are in `cited-audit.md`.

| Cited result | Why it is believed true | Residual risk |
|---|---|---|
| `interp_bound` (16.1) | Residue theorem: poles at `z` and at the nodes, and each small circle encloses one node only (`r ≤ δ/2`, `\|z − x\| ≥ 2r`). The remainder of the Taylor expansion of order `T` has no residue. The estimates are the trivial ones. | low |
| `kummer_sqrt_indep` | The `β_c` are eigenvectors of `Gal(K(β)/K)` with characters `g ↦ gβ_c/β_c`. Pairwise distinct classes give distinct characters, and so linear independence. | low |
| `masser_discr` | One generator: `\|disc\| ≤ D^D M(α)^{2D−2}`. The multiquadratic examples are consistent. | low–medium (strong `max_j` form; as in [M] and [1]) |
| `matveev1_lemma51` | The section densities are symmetric and quasi-concave (Brunn–Minkowski). For a symmetric convex `C` inside a disc of radius `T`, `C ∩ D_s ⊇ (s/T)C`, which gives the factor `(η₀/η)^χ`. | low |
| `matveev_lemma81` | `d = lcm(1..H)^{m₀}` clears all the Hasse derivatives, and `log lcm(1..H) = ψ(H) < 1.03883 H` (Rosser–Schoenfeld). | low |
| `matveev_53` | [M] Prop. 5.2 for degree > 1 (`(9/8)d ln(2.2d) ≤ 1.5 D ln(eD)`). For rationals: `±1` has `\|ℓ\| ≥ π`, otherwise `h ≥ ln 2`. | low |
| `matveev_prop51_index` | (5.1) as on p. 1228. Finite index: `fracMult` fixes all the absolute values of `γ`, so it is discrete. | medium (source [5] not checked; *2026-11-30: checked, it agrees, see `remaining.md`*) |
| `matveev_small_relations` | Lemma 4.3 + (5.7). Spot checks hold with room. | medium: used for `r = 1` and `D = 1`, outside the range [M] states |
| `matveev_lemma131` (Siegel) | Scale-covariant in `q`, tight for `J = 1`, and consistent with Bombieri–Vaaler. | medium (source [8] not checked) |
| `matveev_prop192` (zero estimate) | Transcribed from p. 1256–1258. `zeroVal` rewrites (19.2) on monomials. | **highest**: the longest statement, and it can only be checked against the paper |

## What an independent reviewer should look at first

1. `matveev_prop192` against [M] pp. 1256–1259 (hypotheses (19.1), (19.4)–(19.6); conclusion
   (19.7)/(19.8), (19.9)).
2. `matveev_small_relations` for `r = 1` and for `K = ℚ`.
3. `matveev_lemma131` and `matveev_prop51_index` against Matveev's earlier papers [8] and [5].
4. The contract, `Matveev/Statement.lean`, against BMS Theorem 9.4.

## 4. The missing case in [M] §3 (checked 2026-11-28)

**What [M] says** (§3, p. 1221, re-read from the paper): if `κ = 1` (`K ⊆ ℝ`), put
`α'_j = |α_j|` and take the real `ln α'_j`. Then `A'_j = A_j` works and
`|Λ| ≥ |Λ'| = |b₁ ln α'₁ + ⋯ + bₙ ln α'ₙ|`, "hence we can assume that `α_j > 0` and
`ln α_j ∈ ℝ`". [M] treats `α_j = −1` (where `ln α'_j = 0`) separately, by dropping that term.

**What is missing.** Theorem 2.1 assumes that the `ln α_j` are linearly independent over `ℤ`.
The `ln α'_j = ln|α_j|` can be dependent even when the `ln α_j` are not. For example, `α₁ = 2`
and `α₂ = −2`, with `ln 2` and `ln 2 + iπ`, are independent, but `ln|α₁| = ln|α₂|`. Then
Theorem 2.1 does not apply to `Λ'`, and the text does not treat this case.

**What it affects.** Only Theorem 2.1 itself, for real `K` with some `α_j < 0`, with its exact
constant `C(n)`:
* If `Λ' = 0` while `Λ ≠ 0`, then `Λ ∈ iπℤ ∖ 0`, so `|Λ| ≥ π` and there is nothing to prove.
* Corollary 2.3 allows dependent logarithms, and its hypothesis (2.4) holds for `|α_j|` whenever
  it holds for `α_j`. Applying it directly to the positive numbers `|α_j|` gives the bound for
  `Λ'`, and so for `Λ`, with no gap. (For positive numbers, the §3 reduction is not needed.) So
  Corollary 2.3 and the BMS form (Theorem 9.4) are unaffected. Theorem 2.2 with negative `α_j`
  may need the same care as Theorem 2.1, because its hypotheses on the first `r` logarithms do
  not automatically carry over to `|α_j|`. In the literature the real-case
  constant `1.4·30^{n+3}n^{4.5}` is usually stated for positive real `α_j` anyway.
* For Theorem 2.1 itself the case is very likely true. The relations among the `ln|α_j|` come
  from `∏α_j^{m_j} = ±1` and form a rank-1 lattice, so one elimination step should do it. But
  this was not carried out with [M]'s exact constant: a crude elimination loses too much for
  very large `n` (`m6c.md` 7b6).

**What the Lean proof does.** It never needs the case. The real contract assumes `σα_i > 0`.
The complex contract with a real `σ` reduces to the real one by `α'_i = ±α_i`. The remaining
mixed case is handled over `ℚ(α, i)` (`m6c.md` 7b6, `Matveev/ReduceField.lean`).

**Is it known?** A web search (2026-11-28) found no erratum and no discussion of it. Experts may
regard it as routine. This is worth asking about, not announcing as an error.

## 5. Independent review (2026-11-28)

A different AI model reviewed the statements at commit `4fd1ff0` (report received 2026-11-28).
*Corrected 2026-11-30:* an earlier version said that each of its claims was checked. What we
checked: the scope differences of Theorems 2.1 and 2.2 and Corollary 2.3, the stale count, the sign
argument (now a theorem), the axioms of the Baker theorems, and both derivations for
`matveev_small_relations` (given (4.1), (5.3), (5.6) and Lemma 5.3). What we did **not** recheck:
its comparisons of the cited results with the published papers, including Prop. 19.2 and the papers
we do not have. Those rest on the reviewer.

*Update 2026-11-30:* `kummer_sqrt_indep` and `interp_bound` are proved, and `matveev_lemma81` is
proved, including the Rosser–Schoenfeld bound it needs. Later the same day `matveev1_lemma51`,
`masser_discr`, `matveev_lemma131` and `matveev_53` were proved too, and on 2026-12-01
`matveev_prop51_index` and `matveev_small_relations` (also for `r = 1` and `D = 1`), and then `matveev_prop192`, the last
one. No result is cited any more. The risks in the table above no longer apply, and the only statements to review are those of the contract.

**It agrees on the main points.** `matveev` matches BMS Theorem 9.4. Mathlib's height
normalization is `D·h`. None of the ten cited results is false or stronger than its source. It
checked the encoding details of Prop. 19.2 independently: the falling factorial for `∂₀`, the
multipliers `b_{j₀}k_j − b_jk_{j₀}`, `μ_{j₀} = 0`, the Kronecker shift at `ν = n`, and the
indices in (19.7) and (19.8). It also identified `fracMult` with [M]'s `𝓜ₙ`.

**It corrected one claim of ours.** `baker_effective` is a fixed-field, non-explicit form of
Baker's Theorem 3.1, not Theorem 3.1 itself (§3 and the README are now corrected).

**It closed the two [verify] notes on `matveev_small_relations`.**
* *Rank 1.* Let `λ` generate the `ℤ`-span of the `ℓ_j`, so `ℓ_j = t_jλ` with `gcd(t_j) = 1`.
  With the norm `|t|·H(λ)`, `H(λ) = max(Dh(e^λ), |λ|)`, each `t_j` has norm
  `H(ℓ_j) ≤ A_j`, since `h(x^t) = |t|h(x)`. In (4.1), `B(‖·‖, 1)/Vol₁ M = 1/H(λ)`, and
  `1/H(λ) ≤ 1.5D ln(eD)` by (5.3). So the product is at most `1.5√n D ln(eD) Ω`, which is
  below `4√n(nR)^{1/2}Ω`. (We re-derived this step by step.)
* *`D = 1`.* Lemma 5.3 gives `B(‖·‖, r) ≤ 3^{r/2}` and (5.6) gives `Vol_r M ≥ P₁⋯P_r`. With
  `binom(n, r) ≤ n^r/r!`, the factor is `u_r = 3^{r/2}/(√(r!)P₁⋯P_r) ≤ 4` (`u₁, u₂ < 4`, and
  `u_{r+1}/u_r < 1` for `r ≥ 2`), so the bound is at most `4n^{r/2}Ω`.

**It noted scope differences in the intermediate theorems.** These do not affect the contract,
but the names should not suggest more than the code proves:
* `matveev_thm21`, `matveev_thm22` and `matveev_cor23` assume real logarithms when
  `chi σ = 1` (`hreal`; see §4).
* `matveev_thm22` puts the `0.16` floor on every `A_j`. [M] exempts the independent block.
* `matveev_cor23` uses `B ≥ max|b_j|` rather than [M]'s weighted `B`, and only the first branch
  of [M]'s `C₁ = min{…, 2^{6n+20}}`. Both choices make the statement weaker.

So these are [M]'s Theorems 2.1 and 2.2 and Corollary 2.3 *in the forms the contract needs*.

**It suggested an addition.** The real contract assumes `σα_i > 0`, but the sharp real constant
also holds for any nonzero real `σα_i`. If `y = ∏σ(α_i)^{b_i} < 0`, then `|y − 1| > 1`.
Otherwise replace `α_i` by `±α_i > 0`, which changes neither `y` nor the heights, and
`|log|σα_i|| ≤ |Log σα_i|`. `ContractReduction.lean` already does this when it derives the
complex contract for a real `σ`. ✅ Added as `Matveev.matveev_real_signed`
(`Matveev/StatementSigned.lean`, 2026-11-28). Its axioms are the same as those of `matveev_real`.
