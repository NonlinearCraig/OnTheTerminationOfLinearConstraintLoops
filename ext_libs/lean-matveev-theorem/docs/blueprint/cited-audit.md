# Audit of the cited results (2026-11-28)

> **Now 0.** All 14 below have since been proved, the last one (row 10, the zero estimate) on 2026-12-01. The independent
> review of 2026-11-28 (`release-review.md` §5) also closed the open notes on row 13.

After M6c7, the only `sorry`s in the repository were the 14 cited 📌 theorems in `Matveev/Cited/`.
All 14 were used on the path to `Matveev/Statement.lean`. A false cited statement would make the
proof vacuous, so each Lean statement was read against its source and checked for edge cases
where the Lean form could say more than the source (empty index sets, `0⁻¹ = 0`, `finprod`
conventions, real versus rational exponents).

**Result: none of the 14 statements was found to be false or stronger than its source.** Three
carry open verification notes, marked ⚠ below. None of these notes points to an actual error.

| # | Theorem (file) | Source | Used in | Verdict |
|---|---|---|---|---|
| 1 | `blichfeldt_count` (Blichfeldt) | Cassels Ch. 3 Thm 1; [M] §10 | `Multipowers` | ✅ **now proved** (`Matveev/BlichfeldtProof.lean`). The `≥` form of a classical theorem. The covolume of `Λ ⊇ ℤⁿ` is `1/[Λ:ℤⁿ]`; `S` bounded, so `P` is finite. Empty `ι`: `P = {0}`. |
| 2 | `logHeight₁_ringHom` (HeightBaseChange) | Bombieri–Gubler 1.5.13 | `Half18b`, `ReduceField` | ✅ **now proved** (`Matveev/HeightBaseChange.lean`). `logHeight₁ = [K:ℚ]·h`, so both sides are `[K:ℚ][L:ℚ]h`. |
| 3 | `wLen_ringHom` (HeightBaseChange) | same | `Phi185` | ✅ **now proved** (`Matveev/WLenBaseChange.lean`). Arch: over each place `v` of `K`, the archimedean entries of `L` (complex ones counted twice) number `[L:K]` times `v`'s own multiplicity, and they restrict to `v`. Nonarch: `|f x|_w = |x|_v^{e f}` and `Σ e f = [L:K]`. `p = 0` or `J = ∅`: both sides are `0`; with infinite support `finprod = 1`, but the arch factor is `0`. |
| 4 | `interp_bound` (Interpolation) | [M] (16.1), residue theorem | `Extrap` | ✅ **now proved** (`Matveev/InterpFormula.lean`). Residues at `z` and at the `x_k`; only Taylor terms `τ ≤ T` contribute. Each small circle encloses only its own pole (`r ≤ δ/2`, `|z−x| ≥ 2r`), so disjointness is not needed. `X = 0` is Cauchy's formula. |
| 5 | `lemma161_small_circle` (Interpolation) | [M] Lemma 16.1 = [1] Lemma 9.1 | `Extrap` | ✅ **now proved** (`Matveev/SmallCircle.lean`, blueprint `small-circle.md`). The `X = 1` case was checked by hand, and the `\|z\| → ∞` asymptotics have a margin of `2^X`. Earlier numerical check: worst ratio 0.74. |
| 6 | `kummer_sqrt_indep` (Kummer) | Lang VI §8; [15] Lemma 3 | `Kummer18`, `KummerSplit` | ✅ **now proved** (`Matveev/KummerProof.lean`). The classical fact that square roots in distinct classes `K^×/K^{×2}` are `K`-independent (char ≠ 2). `hdist` with `a = 0` is consistent with `hβ0`. |
| 7 | `masser_discr` (Masser) | [M] Lemma 14.1 = [1] Lemma 6.2 (Masser) | `DiscBound`, `Lemma142` | ✅ **now proved** (`Matveev/DiscHeight.lean`). Transcribed from p. 1246. `D h = logHeight₁` turns `2D(D−1)h` into `2(D−1)a`. Empty `ι`: `K = ℚ`, `0 ≤ 0`. A multiquadratic example `ℚ(√p₁,…,√p_k)` is consistent. The single-generator case is `\|disc\| ≤ D^D M(α)^{2D−2}`. |
| 8 | `matveev1_lemma51` (Matveev1Lemma51) | [1] Lemma 5.1; [M] §10 | `Multipowers` | ✅ **now proved** (`Matveev/SectionVolume.lean`). `sup_𝒲 \|w·ℓ\| ≤ nL/2 = L/η₀`. Symmetric log-concave section densities (Brunn–Minkowski) give the factor `t^ρ`, `t = η₀/η`, `ρ ≤ χ`; `hreal` gives `ρ = 1` for `χ = 1`. Empty `ι`: `0⁻¹ = 0` makes the left side `0`. |
| 9 | `matveev_lemma81` (MatveevLemma81) | [M] Lemma 8.1 (8.2) = [13] | `AuxSystem` | ✅ **now proved** (`Matveev/LcmHasse.lean`, `rosser_schoenfeld_psi`). Checked against p. 1233. `m₀ = 0` forces `d = 1`, consistent: `Δ(x, l, H)` is a product of binomials `C(x+H, H)`, which are integers for every `x ∈ ℤ`. |
| 10 | `matveev_prop192` (MatveevProp192) | [M] Prop. 19.2 | `Transfer20`, `Apply192` | ✅ **now proved** (`Matveev/Zero*.lean`, `zero-estimate.md`). Transcription in `pdf-transcriptions.md` §19. `zeroVal` rewrites (19.2) via (3.1); `descFactorial` is `0` when `k₀ < μ₀`. "For some `S`" equals [M]'s maximum, which is attained. |
| 11 | `matveev_prop51_index` (MatveevProp51) | [M] (5.1) = [5] Thm 6.2 | `Setup20`, `Setup7b` | ✅ **now proved** (`Matveev/FracLattice.lean`, `Matveev/IndexBound.lean`). (5.1) checked against p. 1228. The extra claim `[𝓜ₙ : ℤⁿ] < ∞` holds for `fracMult` (real `l`): off the kernel of `l ↦ Σ l_jΛ(α_j)`, the image lies in the `S`-unit lattice; the kernel is a rational subspace, and on it `l ↦ Σ l_jℓ_j ∈ 2πiℝ` is injective on `ℤ^k`, so `k ≤ 1` and the `l` there are rational with bounded denominators. Hence `𝓜ₙ` is discrete. |
| 12 | `matveev_53` (MatveevProp52) | [M] Prop. 5.2, (5.3) = [11] Cor. 4 | `Setup7b` | ✅ **now proved** (`Matveev/MahlerBound.lean`). `d = 1` was handled by hand (`±1`: `\|ℓ\| ≥ π`; otherwise `h ≥ ln 2`). Roots of unity: `\|ℓ\| ≥ 2π/m` against `φ(m) ≤ D`. `ℓ ≠ 0` excludes `x = 1`, `ℓ = 0`. |
| 13 | `matveev_small_relations` (MatveevRelations) | [M] (21.5): Lemma 4.3 + (5.7) | `Thm22Mid` | ✅ **now proved** (`Matveev/SmallRelations.lean`). Before that: **[verify] `D = 1`**: [M] uses (5.6) there instead of (5.7). Spot checks (`ℚ`, `n = 2`, `r = 1`, with `2, 4`, with `−1, 1` and `2πi`, and with `2^a, 2^b`) all hold with room (`≤ 8A₁A₂`). Also used for `r = 1`, beyond [M]'s `1 < r < n`; the file docstring has the estimate. |
| 14 | `matveev_lemma131` (MatveevSiegel) | [M] Lemma 13.1 + (13.2) = [8] Thm 3 | `Lemma152` | ✅ **now proved** (`Matveev/SiegelWeighted.lean`). [8] not available; follows [M]'s wording. Checks: `K = ℚ`, `I = 0`, `q ≡ 1` gives `p = e₁`; `J = 1`, `I = 0` is an equality; it scales correctly under `q ↦ c q`. It is a special case of [M]'s weights. |

⚠ (7, Masser; proved since): no open note in the file, but the multi-generator form with `max_j h(α_j)`
rather than `Σ_j h(α_j)` is the strongest quantitative claim among the general-theory citations.
It is as stated in [M] and [1], and the examples are consistent with it.

## Checked against [1] (2026-11-30)

[1] (Matveev, part I, Izv. Math. 62:4 (1998), 723–772) was not available when this audit was made. It
has been read since (the page images of the statements and the proofs of Lemmas 5.1, 6.2 and 9.1).

| Row | [1] | Finding |
|---|---|---|
| 8 | Lemma 5.1, p. 738 | Agrees: `Vol(𝒲₀ ∩ ηℰ) ≥ Vol(𝒲₀) min{1, η^ρ}`, for any symmetric convex body. (In the displayed proof the exponent is printed as `−ρ`.) Its proof uses Brunn–Minkowski; ours, for a box, does not. |
| 7 | Lemma 6.2, p. 741 | Agrees, and there is a proof, essentially ours: monomials, Hadamard, an ideal. [1] takes the exponents `D_j − 1` from the tower of fields `K_j`, which gives the sharper (6.5); we grow the set of monomials greedily. We found ours without seeing it. It is not "due to Masser" in [1]; [M] p. 1246 says that Yu states it with reference to Masser's letter to Wüstholz of 8.12.1990. |
| 14 | Lemma 6.1, p. 740 | Agrees with [M] (13.1), with the better `γ = \|Δ\|^{1/(2D)} max{1, ½√J}`, quoted from the 1993 paper ([M] [8], Theorem 3). Ours is the weaker (13.2). Remark 6.1 says that [M] [8] has the weights and does not need independent rows, unlike Bombieri–Vaaler. |
| 9 | Lemma 7.1, p. 742 | Agrees: `d₀ ≤ exp(1.03883 H M₀)`. |
| 5 | Lemma 9.1, p. 749 | Agrees, and there is a proof, different from ours (`small-circle.md`). |

Three more papers were read the same day ([M] [5], [M] [8] and a 1996 note); rows 11 and 13 (Lemma 4.3) agree
with them. See `remaining.md`.

[1] does not contain the sources of the four results that were still cited on 2026-11-30. It avoids the zero estimate
(its Lemma 4.1 is a Vandermonde argument), but it assumes the Kummer condition and its bound has an
extra factor `ln Ω′` (p. 727), so it cannot replace Prop. 19.2 for the statements proved here.

## Not covered by this audit

* The proofs in the sources themselves; we cite them.
* Whether [M]'s proof of the main theorem has other gaps like the §3 gap (`m6c.md` 7b6). That gap
  was found by formalizing, and the formal proof avoids it. The cited results are used only
  through their Lean statements, so a gap in [M] elsewhere cannot affect the Lean proof.

## Candidates to prove rather than cite

Done (2026-11-28): `logHeight₁_ringHom`, `wLen_ringHom` (via ideal norms) and `blichfeldt_count`
(averaging the count `#{g ∈ Λ : x − g ∈ S}` over a fundamental domain of `Λ`, whose volume is
`covolume ℤⁿ / [Λ:ℤⁿ] = 1/N` by `ZLattice.covolume_div_covolume_eq_relIndex`), and
`lemma161_small_circle` ((16.3); [M] gives no proof, and ours was found without [1], which has one: `small-circle.md`).
Then (2026-11-30) `kummer_sqrt_indep` and `interp_bound`, and `matveev_lemma81`
(with `rosser_schoenfeld_psi`), `matveev1_lemma51`, `masser_discr`, `matveev_lemma131` and `matveev_53`.
Then (2026-12-01) `matveev_prop51_index`, `matveev_small_relations` and `matveev_prop192`. No `sorry` remains.

Assessed after that (2026-11-28), with Mathlib v4.36:
* `interp_bound`: Mathlib has Cauchy's formula for one circle
  (`circleIntegral_sub_inv_smul_of_differentiable_on_off_countable`) but **no residue theorem**,
  for several poles or for poles of higher order. The identity `f = f₁ − f₂` needs one, for
  example through principal parts plus `circleIntegral.integral_sub_zpow_*` and removable
  singularities. That is a multi-session project.
  (Wrong estimate: proved 2026-11-30 in one session.)
* `kummer_sqrt_indep`: needs Kummer theory for the group generated by the `β_c` (only pairwise
  distinct classes are assumed). Mathlib v4.36 treats a single radical. Also multi-session.
  (This estimate was wrong: proved 2026-11-30 in one session, with one automorphism at a time.)
* `matveev_lemma81`: the constant `1.03883` is a Rosser–Schoenfeld bound for `ψ(x)`, which needs
  explicit analytic number theory. `matveev1_lemma51`: needs Brunn–Minkowski.
  (Wrong: a box does not need it; proved 2026-11-30.) The Matveev-specific results (5.1), (5.3), (21.5), Lemma 13.1, Lemma 14.1
and Prop. 19.2 are deep and stay cited. (Lemmas 14.1 and 13.1 and (5.3) were proved 2026-11-30, (5.1), (21.5) and Prop. 19.2 2026-12-01.)

## Order of attack for the remaining citations (2026-11-28; items 1–6 done)

From easiest to hardest. The estimates are rough. Each entry names the Mathlib v4.36 support
it would build on.

1. ✅ **`kummer_sqrt_indep`**: done 2026-11-30 (`Matveev/KummerProof.lean`). No character theory was
   needed: for `c ≠ c'`, an automorphism of the algebraic closure of `K` with
   `β_c/β_{c'} ↦ −β_c/β_{c'}` gives a shorter relation; induct on its size.
2. ✅ **`interp_bound`**: done 2026-11-30 (`Matveev/InterpFormula.lean`). It needed a residue theorem
   only for `F/W`, `F` entire and `W` a product of linear factors (`circle_eq_sum`): remove a factor
   with `dslope`, split two different factors by partial fractions, and integrate `(ζ − a)^{−n}`.
3. ✅ **`matveev_lemma81`**, with **`rosser_schoenfeld_psi`**: done 2026-11-30 (`LcmHasse.lean`, and
   `rosser-schoenfeld.md` for the bound).
4. ✅ **`matveev1_lemma51`**: done 2026-11-30 (`Matveev/SectionVolume.lean`), for `χ = 1` and `χ = 2`
   together. For `S` closed, convex and symmetric, `G_S(x) = vol{w ∈ box : x − Σ w_j ℓ_j ∈ S}`
   satisfies `G_S(x) ≤ G_S(tx)`, by induction on the coordinates: integrating out one of them
   gives the length of an interval, and so `G_S = ∫_{s ≥ 0} G_{S'_s} ds` with `S'_s` again closed,
   convex and symmetric. Then `S` is a small ball, and scaling and a limit give the bound.
   (The estimate "large" was wrong.)
5. ✅ **`masser_discr`**: done 2026-11-30 (`Matveev/DiscHeight.lean`). Grow a set of monomials `α^f`,
   `f ≤ e`, by raising one exponent at a time until they span `K`; then `Σ e_j ≤ D − 1`, which gives
   `max_j h(α_j)`. Compare discriminants through the integral ideal `∏ (n_j, n_jα_j)^{e_j}`, and use
   Hadamard's inequality (AM–GM for the eigenvalues of `BB*`). (The estimate "large" was wrong.)
6. ✅ **`matveev_lemma131`** (Siegel lemma with weights): done 2026-11-30 (`siegel-131.md`), from Minkowski's
   theorem on linear forms. It was rated large: A Bombieri–Vaaler-type statement
   over all places, with the discriminant factor. Mathlib's house version of Siegel's lemma does
   not give this normalization.
7. **`matveev_53`** ([M] Prop. 5.2, from E. M. Matveev, *On algebraic numbers of small logarithmic
   height*, Moscow Univ. Press, 1996, pp. 90–98, in Russian): very large. An explicit Dobrowolski-type lower bound for
   heights.
8. ✅ **`matveev_small_relations`** ([M] (21.5)): done 2026-12-01 (`remaining.md`). It was rated very large: Lemma 4.3 (Minkowski's second
   theorem, Mahler's basis lemma) plus the volume bounds of Lemma 5.3, which themselves use
   Prop. 5.2.
9. **`matveev_prop51_index`** ([M] (5.1) = Matveev 1999): rated very large. Successive minima of the
   extended logarithmic height. ✅ Done 2026-12-01 (`IndexBound.lean`, `remaining.md`).
10. ✅ **`matveev_prop192`** (the zero estimate): done 2026-12-01 (`zero-estimate.md`). It was rated the largest. Wüstholz's multiplicity estimate on
    `𝔾ₐ × 𝔾ₘⁿ` plus [M] §19.

For the remaining items, `remaining.md` supersedes this list. Steps 1–6 are done. From step 7 on, each item is probably a project of its own, and items 7–10
are research-level formalizations. (The estimates for steps 1–6 were all too pessimistic.)
