# Blueprint: Baker's effective theorem, *Transcendental Number Theory* Ch. 3 (milestone M5b)

Source: A. Baker, *Transcendental Number Theory* (CUP 1975), Chapter 3, pp. 22–35. Lemma
numbers below are Baker's Chapter 3 numbers ("L3.n"); "B-n" refers to the Chapter 2 blueprint
(`baker-ch2.md`), which is complete (`Matveev.Baker.baker`).

## Target

> **Theorem 3.1.** Let `α₁, …, αₙ` be nonzero algebraic numbers with degrees at most `d` and
> heights at most `A`, and `β₀, …, βₙ` algebraic with degrees at most `d` and heights at most
> `B ≥ 2`. Then either `Λ = β₀ + β₁ log α₁ + ⋯ + βₙ log αₙ = 0` or `|Λ| > B^{−C}`, where `C > 0`
> is effectively computable from `n, d, A` and the determinations of the logarithms.

Proposed Lean form (in the style of `Statement.lean`: one number field `K`, relative heights):

```lean
theorem baker_effective {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ) {n : ℕ}
    (α : Fin n → K) (ℓ : Fin n → ℂ) (hℓ : ∀ i, Complex.exp (ℓ i) = σ (α i)) :
    ∃ C > 0, ∀ (β₀ : K) (β : Fin n → K) (B : ℝ), 2 ≤ B →
      logHeight₁ β₀ ≤ Module.finrank ℚ K * log B → (∀ i, logHeight₁ (β i) ≤ … log B) →
      let Λ := σ β₀ + ∑ i, σ (β i) * ℓ i
      Λ = 0 ∨ B ^ (-C) < ‖Λ‖
```

`∃ C` (uniform in `β` and `B`) instead of an explicit formula: the proof is constructive and
every threshold is an explicit expression, as in Chapter 2, but Baker's constants are far worse
than Matveev's and have no value of their own. Matveev's theorem (M6) is where the constant
matters. The dependence on `d` and `A` is through `K` and `α`. This is the first **quantitative**
lower bound for linear forms in logarithms; the shape `B^{−C}` (linear in `log B`) is the one
Matveev sharpens.

## How Chapter 3 differs from Chapter 2

1. **Approximate instead of exact vanishing.** One assumes `|Λ| < B^{−C}` instead of `Λ = 0`. The
   auxiliary function's values at integers are then not algebraic. The construction (L3.4)
   makes algebraic *proxies* (with `αₙ` in place of `e^{β₀} α^{β}`) vanish exactly, so the true
   values and derivatives are only *small*: `|Φ_m(l)| < B^{−C/2}`.
2. **Extrapolation of small values** (L3.6) needs an interpolation formula with error terms
   (Baker's (8), via the residue theorem) in place of our exact-zeros Schwarz lemma.
3. **Binomial polynomials** `Δ(x; k) = (x+1)⋯(x+k)/k!` replace `z^{λ₀}`. With `h = ⌊log(kB)⌋`
   this keeps every estimate polynomial in `B`. Their arithmetic needs `v(x; k) =
   lcm(x+1, …, x+k) ≤ (c(x+k)/k)^{2k}` (L3.1), a Chebyshev-type estimate.
4. **Fractional points.** The last extrapolation (L3.7) is to the points `l/k`, which brings in
   the `k`-th roots `αᵢ^{1/k}`, so a bigger number field.
5. **End of proof.** A nonvanishing generalized Vandermonde determinant (L3.3) gives a
   multiplicative relation, hence an integer relation `Σ b'ᵢ log αᵢ = 0` with `|b'| ≤ C₁`.
   **Induction on `n`** then eliminates one logarithm. Chapter 2 had neither the determinant nor
   the induction (independence was a hypothesis).

## Lemmas

| # | Baker | Statement (informal) | Plan / reuse | Shared with M6 (Matveev) |
|---|---|---|---|---|
| C0 | §2 | Heights of `β/βₙ`, `b'ₙβⱼ − b'ⱼβₙ` | `logHeight₁_mul_le`, `_add_le`, `_inv` (have) | §5 heights |
| C1 ✅ | L3.1 | `Δ(x;k,l,m)`: `v(x;k)^m Δ(x;k,l,m) ∈ ℤ`, `Δ ≤ 4^{l(x+k)}`, `v(x;k) ≤ (c(x+k)/k)^{2k}` | New file `BinomialPoly.lean`. LCM bound from Mathlib's `Chebyshev.theta_le_log4_mul_x` and the `ψ − θ` bounds (`ψ(k) = log lcm(1..k)`) | **§8 generalized binomial polynomials** |
| C2 ✅ | L3.2 | `P(x), …, P(x+m), 1, …, x^{n−m−1}` linearly independent | elementary induction on `n` | — |
| C3 ✅ | L3.3 | generalized Vandermonde `det(i^r w_s^i) ≠ 0` | **Replace** by a shift-operator version of `Extraction.lean`: if `u_i = Σ_s P_s(i) w_s^i` (deg `P_s < k`) vanishes for `0 ≤ i < kl` then all `P_s = 0`; apply `∏_{s≠s₀}(E − w_s)^k (E − w_{s₀})^{k−1}` (shift `E`) | §16 interpolation (similar algebra) |
| C4 ✅ | — | Generalize `AuxFunction.lean` from `z^{j₀}` to arbitrary polynomial factors `P_j(z)` (`Q c P m`: `Q₀ = P`, `Q_{m+1} = Q_m' + cQ_m`); index gets the extra coordinate `λ₋₁` | refactor of B3; diagonal chain rule unchanged | §9 auxiliary functions |
| C5 ✅ | L3.4 | Siegel: `p`, not all 0, `|p| ≤ c^{hk}`, proxies vanish for `1 ≤ l ≤ h`, `|m| ≤ k`; hence `|Φ_m(l)| < B^{−C/2}` | `exists_p_vanishes` (B2) with `Δ` coefficients and denominators `v(0;3h)^{m₀}`; new: proxy-vs-true error `|e^{z}−1| ≤ |z|e^{|z|}` | §13, §15 |
| C6 ✅ | L3.5 | size `|f(z)| ≤ c^{hk+L|z|}`; Liouville: `|f(l)| < B^{−C/4}` or `|f(l)| > c^{−hk(1+log(l/h))−Ll}` | `SizeBox`, `LiouvilleBox` (B3), plus the `v(l;2h)` denominators and the proxy error | §6 Liouville |
| C7 ✅ | — | **Approximate interpolation formula** (Baker's (8)): small `f^{(m)}(r)` for `r ≤ R₀`, `m ≤ s` ⇒ small `f` on `|w| ≤ ρ` | **Main new risk** (see below) | **§16 interpolation formula, §17** |
| C8 ✅ | L3.6 | extrapolation: (3) for `l ≤ h k^{εJ}`, `|m| ≤ k/2^J`, `J < 8n/ε` | `vanishes_step` / `lemma4_step` pattern with C7 instead of the exact Schwarz lemma | §17 extrapolation |
| C9 ✅ | L3.7 | proxies vanish at `l/k`, `0 ≤ l ≤ hk^{4n}` | C7 at the points `l/k`; field `K(α^{1/k})` (`IntermediateField.adjoin`, as in B0), `h(α^{1/k}) = h(α)/k` | **§18 division of the argument** |
| C10 ✅ | §4 | C2 + C3 ⇒ `α^{λ/k} = α^{λ'/k}` for distinct `λ, λ'` ⇒ `Σ b'ᵢ log αᵢ = 2πij/k`, `|b'| ≤ 2L` ⇒ `j = 0` | B6-style; `Complex.exp_eq_one_iff` | §7 |
| C11 ✅ | §4 | Induction on `n` ⇒ Theorem 3.1 (`baker_effective`, step 10 below) | C0, C10; `n = 0` trivial | **§7 inductive assumption** |

## Main risk: the approximate interpolation formula (C7)

Mathlib has the Cauchy integral formula on circles
(`Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable`),
maximum modulus, and removable singularities, but **no residue theorem** and no Cauchy theorem
for multiply connected domains. Baker's (8) integrates over a big circle minus small circles
around `1, …, R₀`. Options:

* **(a) Principal parts (recommended to try first).** With `F(z) = ∏_r (z − r)^{s}`, the function
  `g = f/F − Σ_r PP_r` is entire. Here `PP_r` is the principal part at `r`, whose coefficients
  are linear in the `f^{(m)}(r)` with weights the Taylor coefficients of `∏_{r'≠r}(z − r')^{−s}`
  at `r`, bounded by our Cauchy estimates (`ExpPoly.lean`). Maximum modulus for `g` on
  `|z| = R` then gives `|f(l)| ≤ |F(l)|(max_Γ |f/F| + max_Γ |Σ PP|) + |F(l) Σ PP(l)|`. Needs
  removable singularities (`Complex.differentiableOn_update_limUnder_of_bddAbove`) or an
  explicit Taylor-remainder argument.
* **(b) Hermite interpolation with explicit basis**: `f = T + F·g` with `T` the Hermite
  interpolant; exact-zero Schwarz (`Schwarz.lean`) on `F·g = f − T`, and `|T|` small via bounds
  on the basis. This is the same bookkeeping as (a), organized differently.
* **(c) Prove a residue theorem for circles** with finitely many poles inside. This is reusable
  (Mathlib-worthy) but the most work.

This lemma is also Matveev's §16 "interpolation formula", so the work is not M5b-specific.

## Effort and recommendation

M5b is larger than M5a. New: C1 (number theory), C3 (algebra), C4 (refactor), C7 (analysis),
C9 (field extension), C11 (induction). Reused: Siegel, heights, Liouville, the size bounds,
the Schwarz-step and numerics patterns, Lemma 6, extraction.

**Should we do M5b at all, or go straight to M6?** Matveev's proof does not use Baker's
determinant (C3) or his constants. But C1, C4, C7, C8, C9 and C11 have direct counterparts in
Matveev §7–§18, and M5b assembles them into a complete, checkable theorem with a weaker
constant. **Recommendation: do M5b, in the order C1 → C7 → C4 → C5/C6 → C8 → C9 → C2/C3/C10 →
C11.** The pieces Matveev also needs come first (C1, C7, then C4); if we pivot to M6 midway,
little is wasted.

## Suggested first steps

1. ✅ This blueprint.
2. ✅ C1 (standard axioms): `Matveev/BinomialPoly.lean`: `binomPoly`, `binomDelta` (Hasse
   derivative = Taylor coefficient), `exists_pow_mul_binomDelta_eq` (`V^m Δ(x;k,l,m) ∈ ℕ` for
   any common multiple `V` of `x+1, …, x+k`), `norm_binomDelta_le`
   (`|Δ(z;k,l,m)| ≤ 2^{(⌈|z|⌉+k+1)l}`). `Matveev/BinomialLcm.lean`: the common multiple
   `V(x;k) = C(x+k,k)·lcm(1..k)` (`add_dvd_binomCommonMultiple`, via Kummer's theorem
   `factorization_choose'`), `log V(x;k) ≤ k(log((x+k)/k) + 8)` (`log_binomCommonMultiple_le`,
   via Mathlib's Chebyshev bound on `ψ = log lcmUpto`), and the combination
   `exists_binomCommonMultiple_pow_mul_binomDelta_eq`.
3. ✅ C7 (standard axioms): `Matveev/ApproxSchwarz.lean`, `norm_le_of_approx_zeros`. Route (b)
   in its "principal parts" form, with no residue theorem and no removable singularities: the
   Hermite interpolant `T = Σ_a Π_a · t_a(X − a)` (`t_a` = Taylor polynomial of `f/Π_a` at `a`)
   matches the derivatives of `f` of order `< s` at every point (Leibniz' rule + germ equality),
   so the exact Schwarz lemma applies to `f − T`; Cauchy's estimate for `1/Π_a` on `|z − a| = ½`
   gives `|T| ≤ E = ε s |Z| (8R)^{s|Z|}` on `|z| ≤ R`. Result: for `1`-separated points in
   `|z| ≤ ρ`, `3ρ < R`, `R ≥ 1`:
   `|f(w)| ≤ (M + E)(2ρ/(R − ρ))^{|Z| s} + E` on `|w| ≤ ρ`.
4. ✅ C4 (standard axioms): `Matveev/Baker/AuxGen.lean`. `QP c F m` (`Q₀ = F`,
   `Q_{m+1} = Q_m' + cQ_m`; `QP_X_pow` recovers Chapter 2's `Q`), explicit formula
   `QP_eq_sum` (`Σ_μ C(m,μ) c^{m−μ} F^{(μ)}`), the general `fG` over an arbitrary index set with
   polynomial factors `F i` and frequencies `lam i`, the diagonal chain rule `hasDerivAt_fG`,
   `iteratedDeriv_fG_eq_zero` and the small-values form `norm_iteratedDeriv_fG_le`
   (`|f_m^{(k)}(z)| ≤ (N+1)^k ε`, Baker's (7)). Chapter 2 files are untouched.
5. 🔶 C5 (standard axioms so far):
   - ✅ `Baker/ValuesGen.lean`: proxies `τG`, `ξG ∈ K`; `fG_natCast_eq` (`f(l) = (∏ℓ^m)σ(ξ) +
     Σ_i p(i)(∏ℓ^m)σ(τ_i)(e^{lλₙ(ℓ̃ₙ−ℓₙ)} − 1)`, `ℓ̃ₙ = σβ₀ + Σσβ_rℓ_r`), and
     `norm_fG_natCast_sub_le` (error `≤ Σ |p| |∏ℓ^m σ(τ_i)| · 2|lλₙ(ℓ̃ₙ−ℓₙ)|`).
   - ✅ `Baker/ValuesBaker.lean`: `bakerF h a l = Δ(X+a;h)^l`, `F^{(μ)}(x) = μ! Δ(x+a;h,l,μ)`,
     `V^m Q_{c,F,m}(x) = Σ_μ n_μ c^{m−μ}` with natural `n_μ ≤ m! V^m 2^{(x+a+h+1)l}`
     (`BinomialPoly.binomNat`, field-independent).
   - ✅ `Baker/ValuesBakerPlaces.lean`: Chapter 3 indices `Idx3`, `box3`, `F3`, `lam3`; place-wise
     bound for `V^{m₀}ξ` (`abv_ξ3_le`) with `bakerQB = m₀! V^{m₀} 2^{(l+L₋₁+h+1)(L+1)} (L+1)^{m₀}`;
     `logHeight₁_ξ3_le_places`; Liouville `log|σξ| ≥ −h(V^{m₀}ξ) − m₀ log V` (`log_norm_ξ3_ge`).
   - ✅ C5c `Baker/SiegelCh3.lean`: `V3 l La h = V(l; L₋₁+h)`, row scaling
     `δ^{m₀+|m|+(N+1)lL} V_l^{m₀}`, `scale3_mul_τG` (coefficient `= Qd3 · Γd · Ad`, reusing
     `IntegralTerms`), integrality, house bound `houseBound3`, and
     `exists_p_proxies_vanish`: if `2 D R (T+1)^{N+1} ≤ (L₋₁+1)(L+1)^{N+2}`, integers `p`, not all
     0 on `box3`, `|p| ≤ #box · max(1, C_K · houseBound3)`, with every proxy `ξ_{m₀,m}(l) = 0`
     (`1 ≤ l ≤ R`, `m₀ + |m| ≤ T`). Together with `fG_natCast_eq`, `f_{m₀,m}(l)` is then the small
     proxy error.
   **C5 complete.**
7. ✅ C8 (standard axioms only), `Baker/ExtrapCh3.lean` … `Baker/Lemma6.lean`:
   - ✅ C7 sharpened (`ApproxSchwarzSharp.lean`, `ApproxSchwarzNat.lean`): the original C7 bound
     `E = ε s |Z| (8R)^{s|Z|}` loses `log log B` with Baker's parameters (it ignores the distances
     between the points). Keeping `|1/Π_a| ≤ ∏_{b≠a}(2/|a−b|)^s` (`norm_hermiteG_le_sharp`) and, for
     `Z = {1..R₀}`, `∏_{r'≠r}|r−r'| = (r−1)!(R₀−r)! ≥ (R₀−1)!/2^{R₀−1}` (`prod_natGap_eq`) gives
     `E = ε s R₀ (8R)^{sR₀}/((R₀−1)!)^s` (`norm_le_of_approx_zeros_nat`), i.e. about
     `ε (8eR/R₀)^{sR₀}`: no `log h`.
   - ✅ C8a `proxVanish_step` (now with the sharp `E`): the invariant is **exact** vanishing of the proxies
     (`ProxVanish R T`), so the smallness `ε` of `f` at old points is just the proxy error and
     does not degrade from step to step. One step: small values → small derivatives
     (`norm_iteratedDeriv_fG_le`) → approximate Schwarz (`norm_le_of_approx_zeros`) at the new
     points → a nonzero new proxy would contradict the Liouville-type hypothesis `hlower`.
   - ✅ C8b `norm_fG_box3_sub_proxy_le`: proxy error `≤ #box · P · S_l · 2e · lLδ'` when
     `|ℓ̃ₙ − ℓₙ| ≤ δ'` and `lLδ' ≤ 1` (uses the new `termG_natCast_eq`, `norm_termG_box3_le`,
     `F3_map`).
   - ✅ C8c prerequisites (`f4eeea8`): `norm_W_le_of_logs` (`|W| ≤ (N+1)L·max(|ℓ_r|, |ℓ̃ₙ|)`,
     independent of the size `≈ B^D` of the `β`'s; the earlier `norm_W_le` would put `B²` into
     `exp(R|W|)`), `norm_termG_box3_le_of`, and **separate denominators** in `SiegelCh3`
     (`δ_α`, `G_α` fixed, to the power `(N+1)lL`; `δ_β`, `G_β` depending on `B`, to the power
     `m₀+|m| ≤ k`). With a single `δ`, `log |p|` would be `≈ h²L` instead of `≈ hk`.
   - ✅ **C8c numerics** (`Lemma6Step`, `Lemma6Logs`, `Lemma6Numerics`, `Lemma6`). Parameter
     design, checked by hand against Baker's (10)–(11):
     * `n = N+1`, `D = [K:ℚ]`; choose an integer `m ≥ m₀(n, D, data)` and `M = 8nm`;
       `k = t^M`, `ε = 1/M` (so `k^{εJ} = t^J`), `L = k^{1−1/(4n)} = t^{M−2m}`,
       `h = ⌊log(kB)⌋`, `L₋₁ = h − 1`, `R_J = h t^J`, `S_J = ⌊k/2^J⌋`, `J ≤ 8nM`.
     * **Schwarz radius `R = R_{K+1} k^{1/(8n)} = R_{K+1} t^m`** (Baker's choice, independent of
       `ε`), `ρ = R_{K+1}`: gain `R_K S_{K+1} log((t^m − 1)/2) ≈ h k t^K · m log t / 2^{K+1}`.
     * Losses: `L R ≈ h k t^{K+1−m}` (needs `m ≥ 2`, then `t` large), and the Liouville term
       `≈ c(D) h k (1 + log(R_{K+1}/h)) = c(D) h k (1 + (K+1) log t)`. At `K = 0` the ratio
       loss/gain is `≈ 2c(D)/m`, so **`m` must be large in terms of `D`** (Baker: `ε < c^{−1}`).
     * Counting (C5c): `(L+1)^{n+1}` vs `2D(k+1)^n`: exponent gap `m(6n−2) ≥ 1`.
     * Uniformity in `B ≥ 2`: every loss is `≤ c(t, m) log B` (as `h ≤ log k + log B + 1`), so
       `|ℓ̃ₙ − ℓₙ| < B^{−C}` with `C ≥ C₀(t, m)` makes the proxy error and `E` negligible.
     * ✅ Stages 1–2 (`Baker/Lemma6Ch3.lean`): `proxVanish_step_of_exp` reduces the step to a
       Liouville bound `e^{−V} ≤ |∏ℓ^m||σξ|` for nonzero proxies plus three conditions
       `M q^{R₀s}`, `E`, `ε < e^{−V}/4`; `exp_neg_le_norm_proxy` gives the Liouville bound with
       `V = T·B + H + m₀ log V_l` (`H` any bound for `h(V_l^{m₀} ξ)`, e.g. from
       `logHeight₁_ξ3_le_places`; needs `ℓ_r ≠ 0`).
     * Stage 3 plan: treat `h` as a free natural with `M log t ≤ h` and `log B ≤ h + 1` (instead
       of `h = ⌊log(kB)⌋`; that is all the numerics use). Then, with `x = t`:
       (i) `log M + V + log 4 < R₀ s log((x^m − 1)/2) ≈ h k x^K m log x / 2^{K+1}`. The worst
       loss is `(D+1)(k h/2^K)(K+1) log x` (from `T log V_l` and `m₀ log V_l`): ratio
       `2(D+1)(K+1)/(m x^K)`, so `m ≥ 4(D+1)`. The other losses (`R·Wb`, `⌈R⌉L`, `log P ≈ c h k`,
       `T B`, `k·h(β)`) are `o(gain)` as `x → ∞`, uniformly in `K < 8nM` for `x ≥ 2^{c n² m}`.
       (ii)–(iii) `log E`, `log ε` contain `−C log B`; every positive term is `≤ c(x, m) h ≤
       c'(x, m) log B` (`B ≥ 2`), so `C ≥ C₀(x, m)` suffices.
     * ✅ Stage 3, as formalized. `t = 2^a` (so `S_J = 2^{aM−J}` exactly), `M = mexp N m =
       8(N+1)m`, steps `J ≤ J_max ≤ a(m−1)` (so `t^{m+1} L ≤ S_{J+1}`).
       - `proxVanish_step_explicit` (`Lemma6Step`): one step with `M = supB`, `ε = epsB`,
         `V = liouV`, reduced to (N1) `log M + V + log 4 < R₀ s (m log t − log 4)` and (N3)
         (the interpolation error, using `R₀! ≥ R₀^{R₀}e^{−R₀}`, which removes Baker's
         `log h`).
       - `Lemma6Logs`: `log stBound`, `log supB`, `log epsB`, `log houseBound3`, `liouV` bounded
         in terms of one scale `Λ = g h` (`log T, log(L+1), log(L₋₁+1), log B_c ≤ Λ`).
       - `lemma6_numerics`: with the unit `U = R₀ s`, every loss is `≤ c U`. The main one is
         `(D+1) s log V_{R₁} ≤ 2(D+1)((a+1) log 2 + 8) U` (`log_V3_step_le`). Siegel's
         `log P ≤ g h k cP6` (`siegelP_bound`) costs `≤ 2 g cP6 U` since `h k ≤ 2U`. The
         conditions are `HN1 : 2(D+1)((a+1) log 2 + 8) + Q6 < m a log 2` (on `m`, `a`:
         take `m ≥ 4(D+1)+1` and then `a` large) and `log δ' + h t^{J_max} k · Cδ6 ≤ 0`
         (on the approximation `|ℓ̃ₙ − ℓₙ| ≤ δ'`).
       - `lemma6` (`Lemma6`): Siegel (`count_ok` derives the counting condition from `HN1`),
         then induction on `J`. Output: `p ≠ 0` on the box, `|p| ≤ P`,
         `log P ≤ g h k cP6`, and `ProxVanish (h−1) L h p (h t^J) (k/2^J)` for all
         `J ≤ J_max`.
       - Inputs left to C11: `h ≥ M a log 2`; `log B_c, log G_β, H_β ≤ g h` (from the heights
         of the `β`'s, `g` a constant times `D`); `ℓ_r ≠ 0`; and choosing `m, a` with `HN1` and
         `J_max` (`8nM` in Baker; here `≤ a(m−1)`, so `a ≥ 64 n²` roughly).
6. ✅ C6 (standard axioms): `Baker/SizeBox3.lean`. `norm_eval_QP_bakerF_le`
   (`|Q_{c,F,m}(z)| ≤ (m+1) m! C^m 2^{(⌈R⌉+a+h+1)l}`), `norm_fG_box3_le`
   (`|f(z)| ≤ #box · P (m₀+1) m₀! max(LB,1)^{m₀} 2^{(⌈R⌉+L₋₁+h+1)(L+1)} (2(L+1)B²)^T
   e^{2(N+1)(L+1)B²R}` on `|z| ≤ R`), and `map_bakerF` (the `K`-factors map to the `ℂ`-factors, so
   C5's values are values of this function).
8. ✅ C9 (Baker's Lemma 7, "division of the argument"). Why `k`-th roots: at the end (C10)
   a coincidence `w_λ = w_{λ'}` of frequencies must give an integer relation `Σ b_r ℓ_r = 0`
   *without* a `2πi j` term (the induction cannot absorb `2πi`). At the points `l/k` the
   frequencies are `ω_λ = exp(Σ λ_r ℓ_r / k)`, and `ω_λ = ω_{λ'}` gives
   `Σ (λ_r − λ'_r) ℓ_r = 2πi j k`; since `|λ − λ'| ≤ L < k^{1−1/(4n)}`, `j = 0` for `k` large.
   Steps:
   - ✅ **C9a** (`Matveev/KummerField.lean`, standard axioms): `K' = σ(K) ⊔ ⨆_r ℚ(ω_r) ⊆ ℂ` with `ω_r^k = σ(α_r)`; it is a
     number field of degree `≤ D (kD)^{n}` (each `ω_r` is a root of `P_r(X^k)`,
     `P_r = minpoly α_r`; `finrank_sup_le`); houses: `house (σ β) ≤ house β`,
     `house (δ ω_r) ≤ G` if `δ, house(δ α_r) ≤ G`; integrality of `δ ω_r`; and the
     **house Liouville inequality** `1 ≤ |τ x| · house(x)^{[K':ℚ]−1}` for a nonzero algebraic
     integer `x` (from Mathlib's `norm_norm_le_norm_mul_house_pow`). Crude, but every loss
     stays linear in `h` and the extrapolation gain (`J_max` up to `a(m−1)`) beats any fixed
     power of `k`.
   - ✅ **C9b** (`Matveev/BinomialDenom.lean`, standard axioms; `cleared_binomPoly`,
     `binomNum_le`, `oddFact_dvd_prod`): denominators at `l/k`. `Δ(l/k + a; h) = ∏_{i ≤ h}(l + (a+i)k)/(k^h h!)`; with
     `k` a power of 2 the odd part of `h!` divides `∏(l + (a+i)k)` (pick `y` with
     `k y ≡ l` mod the odd part; then `∏(l + (a+i)k) ≡ k^h ∏(y + a + i) ≡ 0`), so
     `k^h 2^h Δ(l/k + a; h) ∈ ℤ` and no `h log h` appears.
   - ✅ **C9c** (`Baker/ValuesFrac.lean`, standard axioms): the proxy
     `ξ'(l) = Σ_i p(i) F_i(l/k) ∏_r ω_r^{lλ_r} ωₙ^{lλₙ}` (`ξFrac`, any field; no `β`'s at
     order 0), `map_ξFrac` (embeddings map it to the proxy of the images), `fG_frac_eq`
     (`f(l/k) = ξ'_ℂ + Σ_i p(i) F_i(l/k) ω^{lλ_i}(e^{(l/k)λₙ(ℓ̃ₙ−ℓₙ)} − 1)` with `ω = e^{ℓ/k}`),
     `norm_fG_frac_sub_le` (error `≤ #box · P · 2^{(⌈l/k⌉+L₋₁+h+1)(L+1)} e^{(l/k)(N+1)LB_ℓ}
     · 2(l/k)Lδ'`).
   - ✅ **C9d** (`Baker/SmallFrac.lean`, standard axioms): smallness of `f = f_{0,0}` anywhere on
     `|w| ≤ R₀ t` from `ProxVanish R₀ T` (the output of `lemma6` at `J = J_max`, with
     `R₀ = h t^{J_max}`, `T = k/2^{J_max}`): `norm_fG_zero_le_of_proxVanish` (approximate
     Schwarz with all `s ≤ T` derivatives) and `norm_fG_zero_le_explicit`:
     `|f(w)| ≤ supB (4/t^m)^{R₀ s} + 2 (N+1)^s · epsB · s R₀ (R₀ (8 e t^{m+1})^{R₀})^s`.
     Taking `s = T` uses all the multiplicity: the gain is `≈ R₀ T m log t = h k (t/2)^{J_max}
     m log t`, which must beat the Liouville loss in `K'` (`≈ [K':ℚ] · h k^{N+2}`) in C9e.
   - ✅ **C9e** (standard axioms): house Liouville in `K'` + numerics ⇒ `ξ'(l/k) = 0` for
     `0 ≤ l ≤ h Y_c`.
     * Part A (`Baker/LiouvilleFrac.lean`): `C ξ'` is an algebraic integer of `K'` with
       `C = fracScale = (k^h 2^{v₂(h!)})^{L+1} δ_α^{(N+1)lL}` (`cleared_F3`, `fracProd_eq`),
       `house(C ξ') ≤ fracHouse = #box · P · A · G_α^{(N+1)lL}`, and
       `ξ'_ℂ ≠ 0 ⟹ 1 ≤ C |ξ'_ℂ| H^{D(kD)^{N+1}}` (`one_le_liouville_frac`).
     * Part B (`Baker/Lemma7.lean`): `ξFrac_eq_zero`: the proxy vanishes if
       `C (smallFracBound + fracErrBound) H^{D(kD)^{N+1}} < 1`.
     * Part C (`Baker/Lemma7Numerics.lean`): `lemma7_numerics`, every factor `≤ exp(h · c)`:
       `C H^{D'} ≤ exp(h Z9)`, Schwarz term `≤ exp(h(…) − U((ma − 6) log 2 − (N+1)B_ℓ))`
       (`U = h 2^{aJ} T`), the two `δ'` terms `≤ δ' exp(h CE9)`, `δ' exp(h CF9)`. Conditions:
       `HN9 : Z9 + (N+3)g + gk cP6 + 2 < 2^{aJ} T ((ma − 6) log 2 − (N+1) B_ℓ)` (parameters
       only; true for `J` large since `2^{aJ}T = k 2^{(a−1)J}` while `Z9 ≈ D' (N+1) Y_c L log G_α`
       with `D' = D(kD)^{N+1}`), `Hδ9 : log δ' + h(Z9 + CE9 + CF9 + 4) ≤ 0`, and
       `Y_c ≤ k 2^{a(J+1)}`.
     * `lemma7` (`Baker/Lemma7Main.lean`): from `lemma6` at `J_max`: `p ≠ 0`, `|p| ≤ P`,
       `log P ≤ ghk cP6`, the `ProxVanish` chain, and `ξ'(l) = 0` for all `l ≤ h Y_c`.
       Inputs left to C11: choosing `Y_c` (C10 needs about `2 (L+1)^{N+2}`), `J_max`, `a`, `m`
       with `HN1`, `HN9`, and `δ' = B^{−C}` with `C` large for `Hδ`, `Hδ9`.
9. ✅ C10 (with C2, C3; standard axioms): from the vanishing at `l/k` to a relation.
   - ✅ **C10a** (replaces C3; `Matveev/ShiftVandermonde.lean`, standard axioms):
     `eq_zero_of_sum_eval_mul_pow_eq_zero`: if `w_s` (`s ∈ S`) are distinct and nonzero,
     `deg P_s < d`, and `Σ_s P_s(j) w_s^j = 0` for `j < |S| d`, then all `P_s = 0`. Proof: with
     the Euler operator `θ = X d/dX`, `Σ_j R_j u(j) = Σ_s (P_s(θ)R)(w_s)` (`eval_twist`); take
     `R = (X − w_{s₀})^e ∏_{s≠s₀}(X − w_s)^d`; `θ` lowers the order at `w` by one and multiplies
     the cofactor's value by `e w` (`euler_iterate_root`), so only `s₀` survives, with value
     `lead(P_{s₀}) e! w_{s₀}^e ∏(w_{s₀} − w_s)^d ≠ 0`. No determinant needed.
   - ✅ **C10b** (C2, Baker's Lemma 2; `Matveev/BinomialIndep.lean`, standard axioms;
     `shift_indep`, `binomFamily_indep`): the polynomials `Δ(X + a; h)^{b+1}` (`a < h`, `b ≤ L`) are
     linearly independent. (i) If `deg P = n` and `Σ_{j≤m} c_j P(X+j)` has degree `< n − m`,
     the top `m+1` coefficients give `Σ_j c_j j^s = 0` for `s ≤ m` (triangular, diagonal
     `lead(P) C(n,s)`), so `c = 0` (evaluate the Lagrange-type polynomial `∏_{j≠j₀}(X − j)`; no determinant). (ii) Downward induction on `b`
     (degrees `h(b+1)` separated by `h`).
   - ✅ **C10c** (`Baker/Relation.lean`; `ξFrac_eq_sum_lam`, `frac_coincidence`,
     `int_relation_of_eq`, `exists_int_relation`): group the proxies at `l/k` by `λ`: `Σ_λ P_λ(l) ω_λ^l`,
     `P_λ(x) = Σ_{a,b} p(a,b,λ) Δ(x/k + a; h)^{b+1}` of degree `≤ h(L+1)`. With
     `h Y_c ≥ (L+1)^{N+1}(h(L+1)+1)`, distinct `ω_λ` would force all `P_λ = 0`, hence `p = 0`
     (C10b), contradicting `lemma7`. So `ω_λ = ω_{λ'}` for some `λ ≠ λ'`:
     `Σ_r (λ−λ')_r ℓ_r + (λ−λ')ₙ ℓₙ = 2πi j k`, and `|·| ≤ 2(N+1) L B_ℓ < 2πk` gives `j = 0`:
     an integer relation with coefficients `≤ L`, the input of the induction (C11).
10. ✅ **C11: parameters, elimination, induction ⇒ Theorem 3.1** (`Matveev.Baker.baker_effective`,
    `Matveev/Baker/Theorem31.lean`, standard axioms only).

    **Form of the theorem.** Theorem 3.1 is not part of the contract (`Statement.lean` is
    Matveev's multiplicative form), so we choose the form that the proof needs. We measure the
    `β`'s by *integrality data* instead of heights:

    ```lean
    theorem baker_effective (σ : K →+* ℂ) (α : Fin n → K) (ℓ : Fin n → ℂ)
        (hℓ : ∀ i, Complex.exp (ℓ i) = σ (α i)) :
        ∃ C > 0, ∀ (B : ℝ), 2 ≤ B → ∀ (δ : ℕ) (β₀ : K) (β : Fin n → K),
          0 < δ → (δ : ℝ) ≤ B → IsIntegral ℤ ((δ : K) * β₀) → house ((δ : K) * β₀) ≤ B →
          (∀ i, IsIntegral ℤ ((δ : K) * β i) ∧ house ((δ : K) * β i) ≤ B) →
          let Λ := σ β₀ + ∑ i, σ (β i) * ℓ i
          Λ = 0 ∨ B ^ (-C) < ‖Λ‖
    ```

    (a common denominator `δ ≤ B`, houses `≤ B`). This avoids "denominator ≤ exp(height)",
    which needs ideal norms over the finite places. It specializes to integer coefficients
    (`δ = 1`, `house b = |b|`), the case used for multiplicative forms. A height version can be
    derived later if wanted.

    - ✅ **C11a — sized algebraic numbers** (`Matveev/Sized.lean`: `Sized`, `Sized.norm_le`,
      `Sized.logHeight₁_le`, `Sized.add`/`mul`/`inv`/…, `exists_sized_finset`). For
      `Sized δ G x := 0 < δ ∧ δ ≤ G ∧ IsIntegral ℤ (δ x) ∧ house (δ x) ≤ G`:
      closure under `+`, `·`, integer multiples and inverses (via `N(y)/y` integral for
      integral `y`, `|N(y)| ≤ house(y)^D`, so `1/x` is sized with `G' ≈ G^{2D}`);
      `‖σ x‖ ≤ G`; `logHeight₁ x ≤ D log δ + D log max(1, house(δx)) ≤ 2D log G` (finite
      places contribute nothing for integers; `logHeight₁ (1/δ) = D log δ`). Also the
      existence of denominators and houses for the fixed data `α` (constants `δ_α`, `G_α`).
    - ✅ **C11b — the parameters** (`Matveev/Baker/Params.lean`: `params_ok`, `exists_a`,
      `lrange_ok`). Done with `a ≥ M(2N+3) + 2`, `a > 2(18(D+1) + Q6)`,
      `a ≥ 2(7 + (N+1)B_ℓ)`, `a > C9`: the left side of `HN9` is `≤ C9 · W^{2N+4}`
      (`W = k = 2^{aM}`, `L + 2 ≤ W`, `Y_c ≤ W^{N+2}`, `a ≤ W`), the right side is
      `≥ 2^a W^{2N+4}`. Original plan: given the data constants (`N`, `D`, `B_ℓ`, `B_d`,
      `H_α`, `G_α`, `C_K`, `g`): `m = 4D + 5`, `a ≥ A₀(data)`, `J_max = a(m−1)`,
      `Y_c = (L+1)^{N+1}(L+2)` (so `h Y_c ≥ (L+1)^{N+1}(h(L+1)+1)`). Prove `HN1`,
      `HN9` (everything is `2^{a·poly}` times data constants; the gain `k 2^{(a−1)J_max}`
      wins once `(a−1)(m−1) > 8(N+1)m(2N+5) + c`), `Y_c ≤ k 2^{a(J_max+1)}` and
      `(N+1) L B_ℓ < 2πk` (`L = k 2^{−2am}`).
    - ✅ **C11c — the main step** (`Matveev/Baker/MainStep.lean`, `main_step`). Proved in the
      form `|Λ'| ≤ B^{−C₁}` (so `Λ' = 0` is included), with `g = 2D + 1`, `B_c = B E`
      (`E = 1 + Σ|ℓ_r|`), `B_ℓ = |ℓₙ| + 1 + Σ|ℓ_r|`, `h = ⌈aM log 2 + log E + log B⌉`,
      `δ' = exp(−h K*)`. Original plan: for the normalized form `Λ' = σβ₀ + Σ_r σβ_r ℓ_r − ℓₙ` (all
      `ℓ ≠ 0`, `β`'s sized by `B`): there is `C₁` (data only) such that
      `0 < |Λ'| < B^{−C₁}` implies an integer relation `Σ b_r ℓ_r + bₙ ℓₙ = 0`, `|b| ≤ L₀`, not
      all `0`. Take `h = ⌈log k + log B⌉` (then `h ≥ log k`, `log B_c, log G_β, H_β ≤ g h`
      and `h ≤ c log B`), `δ' = |Λ'|`; `Hδ`, `Hδ9` hold since `log δ' < −C₁ log B` and the
      required constants are `≤ c · h`. Then `lemma7` + `exists_int_relation`.
    - ✅ **C11d — elimination** (`Matveev/Baker/Elimination.lean`: `Sized.one_le_norm_mul_pow`
      (`1 ≤ |σx| G^D`), `normalize` (`Λ = σ(−β_j) Λ'`, `β'` sized by `B^{D+1}`),
      `relation_insertNth`, `eliminate` (`c_j Λ` is a form in the other `n` logarithms, with
      coefficients `c_j β_{s(k)} − c_{s(k)} β_j` sized by `(δ, 2 max(1, L₀) B)`; eliminating
      from `Λ` itself rather than from `Λ'` keeps a common denominator). Original plan: from the relation, `Λ'` is a linear form in one fewer
      logarithm: if `bₙ ≠ 0`, substitute `ℓₙ = −(1/bₙ) Σ b_r ℓ_r`; otherwise eliminate an
      `ℓ_{r₀}` with `b_{r₀} ≠ 0`. The new coefficients are sized by `c(L₀) B^{c}` (C11a).
    - ✅ **C11e — induction on `n`** (`Matveev/Baker/Theorem31.lean`: `baker_core` in the form
      `Λ = 0 ∨ 1 ≤ |Λ| B^C`, `C ∈ ℕ`, by induction over all families at once; `baker_effective`
      with `C + 1`). Done with `j` chosen by `β_j ≠ 0` and `main_step` applied to the split
      `(ℓ ∘ j.succAbove, ℓ_j)` instead of reordering; constants are `Finset.sup` over the `n + 1`
      splits; elimination from `Λ` (C11d). Original plan: `n = 0`: Liouville for `β₀`. Step: drop any `ℓᵢ = 0`;
      if all `βᵢ = 0` (`i ≥ 1`) use Liouville; otherwise reorder so that `βₙ ≠ 0` and divide
      by `−βₙ` (C11a inverse; `|Λ| = |σβₙ| |Λ'|`, `|σβₙ| ≥ B^{−c}`). If `|Λ'| < B^{−C₁}`,
      C11c–d give `Λ'` as a form in `n − 1` logarithms (a subfamily, one of finitely many),
      and the induction hypothesis gives `Λ' = 0` or `|Λ'| > B'^{−C'}`; take `C` larger than
      all of these. The constant is the maximum over the `n` subfamilies (`Finset.sup'`).
    Order: C11a → C11b → C11c → C11d → C11e. The numerics (C11b) are the longest part, in the
    style of `lemma6_numerics`.
