# Blueprint: Baker's theorem (qualitative), *Transcendental Number Theory* Ch. 2

First target inside milestone M5. Source: A. Baker, *Transcendental Number Theory*
(CUP 1975), Chapter 2, §§3–5, pp. 12–21. Lemma numbers below are Baker's.
Lean statements are **sketches**: names and hypotheses still need to be checked by the
compiler.

## Target

> **Theorem 2.1.** If `α₁, …, αₙ` are nonzero algebraic numbers such that `log α₁, …, log αₙ`
> are linearly independent over `ℚ`, then `1, log α₁, …, log αₙ` are linearly independent over
> `ℚ̄`. (The logarithms may be any fixed determinations.)

```lean
theorem baker {n : ℕ} (α ℓ : Fin n → ℂ) (hα : ∀ i, IsAlgebraic ℚ (α i))
    (hℓ : ∀ i, Complex.exp (ℓ i) = α i) (hind : LinearIndependent ℚ ℓ)
    (β₀ : ℂ) (β : Fin n → ℂ) (hβ₀ : IsAlgebraic ℚ β₀) (hβ : ∀ i, IsAlgebraic ℚ (β i))
    (h : β₀ + ∑ i, β i * ℓ i = 0) : β₀ = 0 ∧ β = 0
```

(`α i ≠ 0` follows from `hℓ`.) Corollaries (Baker Thms 2.2–2.4) include Gelfond–Schneider,
which gives a cross-check against the Karatarakis–Wiedijk formalization.

## Design decisions for the formalization

1. **No multivariable calculus.** Baker's `Φ(z₀, …, zₙ₋₁)` is only evaluated, and only
   differentiated, on the diagonal. Define instead, for each multi-index
   `m = (m₀, …, mₙ₋₁)`, the one-variable entire function `f_m(z) = Φ_m(z, …, z)` by an
   **explicit formula** (below). The only calculus fact needed is the diagonal chain rule
   `(f_m)' = Σ_{r<n} f_{m + e_r}`, which can be proved from the explicit formula.
2. **Qualitative = asymptotic.** In Chapter 2 all constants `c, c₁, …` depend only on the data,
   and the argument works "for `h` sufficiently large". State every estimate as
   `∀ᶠ h in Filter.atTop, …` and never compute a constant. (Explicit constants are Chapter 3's
   business, milestone M5b.)
3. **Arithmetic via heights, not norms.** Where Baker multiplies by leading coefficients and
   takes norms, use `Matveev/PolynomialHeight.lean` (height of polynomial values) and Liouville
   (`neg_logHeight₁_le_log_norm`). All algebraic data live in one number field `K` with a fixed
   embedding `σ : K →+* ℂ`.
4. **Integer coefficients.** The coefficients `p(λ)` must be rational integers (used in the
   last step: `|p_t| ≥ 1`). Use Siegel's lemma with `ℤ` unknowns and `𝓞 K` coefficients
   (expand each equation in an integral basis; Mathlib has the house-to-coordinates bound
   `NumberField.basis_repr_norm_le_const_mul_house`).

## Notation (Baker §3)

Suppose the theorem is false. WLOG `βₙ = −1`, so

  (1)  `log αₙ = β₀ + β₁ log α₁ + ⋯ + βₙ₋₁ log αₙ₋₁`.

Parameters: `h` large, `L = ⌊h^(2 − 1/(4n))⌋`, `λ = (λ₀, …, λₙ) ∈ [0, L]^{n+1}`,
`γ_r = λ_r + λₙ β_r` for `r < n`.

Auxiliary function (Baker Lemma 2):

  `Φ(z₀, …, zₙ₋₁) = Σ_λ p(λ) z₀^{λ₀} e^{λₙ β₀ z₀} α₁^{γ₁ z₁} ⋯ αₙ₋₁^{γₙ₋₁ zₙ₋₁}`.

On the diagonal, by (1): `Φ(z, …, z) = Σ_λ p(λ) z^{λ₀} exp(z Σ_{r=1}^{n} λ_r log α_r)`.

**Explicit derivative functions** (this is our definition, design decision 1):

  `f_m(z) = Σ_λ p(λ) · q_{m₀}(λ₀, λₙ; z) · ∏_{1≤r<n} (γ_r log α_r)^{m_r} · exp(z Σ_{r=1}^{n} λ_r log α_r)`

  `q_{m₀}(λ₀, λₙ; z) = Σ_{μ ≤ min(m₀,λ₀)} C(m₀, μ) · λ₀(λ₀−1)⋯(λ₀−μ+1) · z^{λ₀−μ} · (λₙ β₀)^{m₀−μ}`.

(Indexing note: Baker writes the derivative variables as `z₀, …, zₙ₋₁` with `z₀` carrying the
polynomial and `e^{β₀}` factor; check the index ranges against the book before coding.)

## Lemmas

| # | Baker | Statement (informal) | Tools | Milestone |
|---|---|---|---|---|
| B0 ✅ | §3 | Reduction: WLOG `βₙ = −1`; put all `αᵢ, βᵢ` in one number field `K ⊂ ℂ` | `IntermediateField.adjoin`, `NumberField` instance | M5 |
| B1 ✅ | L1 | Siegel: `M` equations, `N > M` integer unknowns, coefficients `≤ U` ⇒ nonzero solution `≤ (NU)^{M/(N−M)}` | Mathlib `Int.Matrix.exists_ne_zero_int_vec_norm_le`; `𝓞 K` wrapper | M3 |
| B2 ✅ | L2 | ∃ `p : [0,L]^{n+1} → ℤ`, not all 0, `|p| ≤ e^{h³}`, with `f_m(l) = 0` for `1 ≤ l ≤ h`, `|m| ≤ h²` | B1, heights of the equation coefficients (M1) | M5 |
| B3a ✅ | L3 | Size: `|f_m(z)| ≤ c^{h³ + L|z|}` | triangle inequality, `|exp| ≤ exp|·|` | M2 |
| B3b 🔶 | L3 | Liouville: for an integer `l ≥ 1`, `f_m(l) = 0` or `|f_m(l)| > c^{−(h³ + L l)}` | `f_m(l) = P · (element of K)` with `P = ∏ (log α_r)^{m_r}`; `logHeight₁_aeval_le`, Liouville (M1) | M1/M5 |
| B4 ✅ | L4 | Extrapolation: for `J ≤ (8n)²`, `f_m(l) = 0` for `1 ≤ l ≤ h^{1+J/(8n)}`, `|m| ≤ h²/2^J` | induction on `J`; diagonal chain rule; **Schwarz lemma with multiplicities** (M2, from Jensen); B3 | M2/M5 |
| B5 ✅ | L5 | `φ = f_0` satisfies `|φ^{(j)}(0)| < exp(−h^{8n})` for `0 ≤ j ≤ h^{8n}` | B4 at `J = (8n)²`; Schwarz lemma; Cauchy estimates | M2/M5 |
| B6 ✅ | L6 | For integers `t ≠ 0` with `|tⱼ| ≤ T`: `|Σ tⱼ log αⱼ| ≥ c^{−T}` | ℚ-independence of the logs; Liouville for `∏ αⱼ^{tⱼ} − 1` (`trivial_lower_bound`, M0); `|e^z − 1| ≤ |z|e^{|z|}` | M1 |
| B7 ✅ | L7 | **Replaced** by extraction (`Baker/Extraction.lean`): for `F = Σ p_i z^{k_i} e^{c_i z}` and any polynomial `W`, `Σ_n W_n F^{(n)}(0) = Σ_i p_i W^{(k_i)}(c_i)`; with `W = (X−c₀)^{k₀} ∏_{ψ≠c₀}(X−ψ)^{k₀+1}` this is `p₀ k₀! ∏(c₀−ψ)^{k₀+1}`, and `|W_n| ≤ (1+A)^{deg W}` | Leibniz, root multiplicities, `iterate_derivative_X_pow_eq_natCast_mul` | M2 |
| B8 ✅ | §5 | Contradiction: write `φ(z) = Σ_{i<RS} pᵢ z^{λ₀(i)} e^{ψᵢ z}`; then `p_t = Σⱼ wⱼ φ^{(j)}(0)`, so `1 ≤ |p_t| ≤ RS · c^{h^{2n+4}} · exp(−h^{8n})`, false for large `h` | B5, B6 (separation `ρ ≥ c^{−L}` of the `ψᵢ`), B7 | M5 |

Dependency order: B1 → B2; B3 → B4 → B5; B6 + B7 + B5 → B8; B0 + B8 → Theorem 2.1.

## Risks and open choices

* **B7 — resolved.** Baker's Hermite interpolation (contour integral + residues) is replaced by
  a differential-operator extraction with the same effect (see below). The original note follows.
* **B7 (Hermite interpolation with coefficient bounds)** is the least standard lemma.
  Baker's proof uses a contour-integral formula and the residue theorem. Mathlib has
  circle integrals and the Cauchy integral formula, but the residue computation for a
  rational function with a high-order pole may be painful. Alternative: a purely algebraic
  proof (explicit Hermite basis polynomials) with crude bounds. Since only the shape
  `(c σ/ρ)^{RS}` matters in Chapter 2, crude bounds suffice. **Decide before starting B7.**
* **B4/B5 analytic step**: Baker uses maximum modulus on `f/F` with
  `F(z) = ∏ₖ (z − k)^S`. This is exactly the Schwarz lemma with multiplicities planned in M2
  (from `AnalyticOnNhd.sum_divisor_le`). Confirm that its form fits B4's inequality (8):
  `|F(l)|·Θ ≤ Θ̄·|f(l)|`, where `Θ` is a lower bound for `|F|` and `Θ̄` an upper bound for `|f|`
  on the circle.
* **B2 bookkeeping**: the equations are indexed by `(l, m)` with `|m| ≤ h²`, and the count
  `M ≤ d^{2n} h (h² + 1)^n` versus `N = (L + 1)^{n+1}` gives `N ≫ M` only because
  `L = h^{2 − 1/(4n)}`. That needs `n ≥ 1` and real-exponent asymptotics; isolate it in a
  pure inequality lemma.
* **Branches of log**: keep `ℓ i` as arbitrary chosen logarithms (`exp (ℓ i) = α i`), never
  `Complex.log`. Baker's argument only uses `exp(z ℓᵢ)`.

## Progress

* ✅ B1: `Matveev/Siegel.lean` (`exists_ne_zero_int_vec_sum_eq_zero`).
* ✅ `f_m` definitions, diagonal chain rule, iterated vanishing form
  (`Matveev/Baker/AuxFunction.lean`: `hasDerivAt_f`, `iteratedDeriv_f_eq_zero`).
* ✅ B3b (Lemma 3, Liouville part): `f_m(l) = (∏ ℓ_r^{m_r}) · σ(ξ)` (`Baker/Values.lean`); height
  bounds for `γ`, `τ`, `ξ` and `Q_j(l)` (`Baker/ValuesHeight.lean`, using the explicit formula
  `Baker/QFormula.lean`); `log|f_m(l)| ≥ Σ m_r log|ℓ_r| − h(ξ)` when `f_m(l) ≠ 0`
  (`log_norm_f_natCast_ge`).
  **Caveat:** `logHeight₁_ξ_le` adds the heights of all `#S ≈ L^{n+1}` terms and is far too weak
  for Baker's parameters (it loses a factor `h^{2n+2}`). Use instead the sharp bound
  `logHeight₁_ξ_le_places` (`Baker/ValuesPlaces.lean`), proved place by place:
  `h(ξ) ≤ D log max(#S · P̄ · (m₀+1) · 2^{m₀} L^{m₀} (l+1)^L · (2L)^{|m|}, 1) + lL (h(αₙ) + Σ h(α_r))
  + m₀ h(β₀) + Σ m_r h(β_r)`. The general tool is `mulHeight₁_le_of_abv_le` (height from bounds at
  each place, constant 1 at the finite places).
* ✅ B3a (Lemma 3, size part), explicit: `norm_f_le` (`Baker/UpperBound.lean`):
  `|f_m(z)| ≤ Σ_j |p(j)| Q̄_j(R) |P_j| e^{R|W_j|}` for `|z| ≤ R`.
* ✅ B4 (Lemma 4) with Baker's parameters: `Matveev.Baker.AlgData.lemma4` (`Baker/Lemma4.lean`),
  standard axioms only. **Parametrization:** `h = t^k` (`k = 8n`), so that every real power of `h`
  is an integer power of `t`: `L = t^{2k−2}`, `R_J = t^{k+J}`, `S_J = ⌊t^{2k}/2^J⌋`, `|p| ≤ exp(t^{3k})`.
  This is enough because the final contradiction needs only one large `h`. (Lemma 2's count still
  works: `(L+1)^{n+1} ≈ t^{16n²+14n−2}` unknowns versus `≈ t^{16n²+8n}` equations.) Ingredients:
  `norm_f_box_le_exp` (`Baker/SizeBox.lean`), `log_norm_f_box_ge` (`Baker/LiouvilleBox.lean`),
  `lemma4_numerics` (both bounds are `≤ C t^{3k+J}`), `lemma4_step`, `lemma4`.
* Lemma 4, explicit form (`Baker/Extrapolation.lean`): predicate `Vanishes R T`;
  `norm_f_le_of_vanishes` (Schwarz lemma with multiplicities at `1, …, R₀`);
  `vanishes_step` (one induction step, given an upper bound `M` on the disc and a Liouville lower
  bound for nonzero values that beats `M (2ρ/(R−ρ))^{R₀ s}`); `vanishes_of_steps` (the induction).
  The step uses `ρ = t^{k+J+1}`, `R = t^{k+J+2}` (so `2ρ/(R−ρ) = 2/(t−1)`) and multiplicity
  `s = ⌊t^{2k}/2^{J+1}⌋`; the Schwarz gain `t^{k+J} s log((t−1)/2) ≥ t^{3k+J} log((t−1)/2)/2^{J+2}`
  beats `C t^{3k+J}` once `t > 2 exp(2^{J+2} C) + 1`.
* ✅ B2 (Lemma 2) with Baker's parameters: `Matveev.Baker.AlgData.lemma2` (`Baker/Lemma2.lean`),
  for `k ≥ 2N + 5` (Baker's `k = 8n = 8(N+1)` qualifies). Its output is exactly `lemma4`'s
  hypothesis; `lemma2_lemma4` chains them (standard axioms only). Ingredients:
  - `Baker/IntegralTerms.lean`: with a common denominator `δ` (hypotheses: `δα_r, δαₙ, δβ_r, δβ₀`
    integral, houses of these and `δ` at most `G`), row `(l, m₀, m)` times
    `δ^{m₀+Σm+(N+1)lL}` turns each `τ_j` into an explicit ℕ-polynomial in `δα, δβ`
    (`scale_mul_τ`); integrality and `house ≤ (m₀+1)(2(L+1)G)^{m₀}(l+1)^L (2(L+1)G)^{Σm}
    G^{(N+1)lL}`.
  - `exists_p_vanishes`: Siegel (`exists_ne_zero_int_vec_sum_eq_zero`) on the rows
    `[1, R] × {m₀ + Σ m ≤ T}`, assuming `2 D R (T+1)^{N+1} ≤ (L+1)^{N+2}` (so the Siegel exponent
    is `≤ 1`).
  - `lemma2_count` (`k ≥ 2N+5`, `t ≥ 2^{N+2} D`) and `lemma2_numerics`
    (`log |p| ≤ C t^{3k−1} + log max(1, C_K)`).
  **For B0:** the hypotheses `δ`, `G` (common denominator and house bounds) and `B` (sizes and
  heights) must be produced from the data.
* ✅ B5 (Lemma 5): `Matveev.Baker.Data.lemma5` (`Baker/Lemma5.lean`): for large `t`, from the
  vanishing of Lemma 4 at `J = k²`, `|φ^{(j)}(0)| ≤ exp(−t^{k²}) = exp(−h^{8n})` for
  `0 ≤ j ≤ t^{k²}`, where `φ = f_{0,0}`. Schwarz with `ρ = t^{k+k²}`, `R = t^{k+k²+1}`, then
  Cauchy on the unit circle; `j! ≤ (t^{k²})^{t^{k²}}`. `lemma2_to_lemma5` chains Lemmas 2, 4, 5
  (standard axioms only): this is the analytic input of B8.
* ✅ B7, by extraction instead of interpolation (`Baker/Extraction.lean`, standard axioms):
  `sum_coeff_iteratedDeriv`, `extraction`, `norm_coeff_extractPoly_le`, and
  `Data.f_zero_zero` (`φ = Σ_j p(j) z^{j₀} e^{z W_j}`). For B8: take `k₀ = max{j₀ : p(j) ≠ 0}`,
  `i₀` a nonzero term with `j₀ = k₀`; injectivity `W_j = W_{j'}`, `j₀ = j'₀` ⇒ `j = j'` comes from
  the ℚ-independence of the logarithms. Then `1 ≤ |p_{i₀}| k₀! ∏|c₀−ψ|^{k₀+1}` (B6 separation:
  `|c₀−ψ| ≥ ½ exp(−(D log 2 + L Σ h(α)))`) and the left side is `≤ (deg W + 1)(1+A)^{deg W}
  exp(−t^{k²})`, with `deg W ≤ (L+1)^{N+2}`, `A ≤ (N+1) L B`.
* ✅ B8: `Matveev.Baker.AlgData.lemma8` (`Baker/Lemma8.lean`, standard axioms): under the
  relation `ℓₙ = β₀ + Σ β_r ℓ_r`, ℚ-independence of `(ℓ_r)_r, ℓₙ` (as `Fin.snoc ℓ ℓₙ`), a common
  denominator `δ` with house bound `G`, a size/height bound `B` and `k ≥ 2N + 8`: `False`.
  Ingredients: `W_sub_W`, `eq_of_W_eq` (injectivity), `sep_le_norm_W_sub` (Lemma 6 separation),
  `norm_W_le`, `lemma8_numerics` (`t^{k²}` against `C t^{(2k−2)(N+4)}`), `lemma8_exponent`.
* ✅ **B0 and Theorem 2.1** (`Baker/Theorem21.lean`, standard axioms): `false_of_numberField`
  produces `δ` (`exists_integral_multiples ℤ ℚ`), `G`, `B` and `k = 2N + 8` and applies `lemma8`;
  `baker` normalizes a nonzero `β_{i₁}` to `−1`, moves `i₁` last (`Fin.succAbove`, independence
  via an injective reindexing), and works in `K = ℚ(α, β)` (`IntermediateField.adjoin`,
  `finiteDimensional_adjoin`) with `σ` the inclusion. **Chapter 2 is complete.**
  *(Former plan for B0, kept for reference:)* Reduce Baker's statement (`β₀ + Σ β_i log α_i = 0` with algebraic
  numbers in `ℂ`, not all `β` zero) to `lemma8`: normalize one `β` to `−1`, put everything in one
  number field `K` with an embedding `σ`, pick `k = 2N + 8`, and produce `δ` (common
  denominator, `exists_integral_multiple`), `G` (houses) and `B` (sizes, heights, `|log|ℓ_r||`;
  note `ℓ_r ≠ 0` by independence). B8 needs
  `|p_t| ≥ 1` for a nonzero coefficient, the separation of the frequencies `ψ_i` (B6), and
  interpolation weights of size `≤ exp(C · RS · L)`, with `RS ≤ (L+1)^{N+2} = t^{(2k−2)(N+2)} ≤ t^{k²}`.
* ✅ Schwarz lemma (`Matveev/Schwarz.lean`), Cauchy estimates (`Matveev/ExpPoly.lean`), order of
  vanishing (`Matveev/OrderOfVanishing.lean`): the analytic inputs of B4 and B5.

## Suggested order of work

1. ✅ B6: `Matveev/IndependentLogs.lean`, with the explicit constant `½·exp(−(D log 2 + T Σ D h(αᵢ)))`.
2. M2 analytic toolkit: Schwarz lemma with multiplicities and Cauchy estimates; then B3a.
3. The `f_m` definitions, the diagonal chain rule, and B3b.
4. ✅ B1 wrapper and B2.
5. ✅ B4, B5.
6. ✅ B7 (extraction), ✅ B8, ✅ B0, ✅ Theorem 2.1.
