# Transcriptions from Matveev 2000 (read from the page images, 2026-11-26)

M6c0 added the formulas of §§3, 8–18 and 20. The numeric audit of them is in `m6c.md` (M6c0).

E. M. Matveev, Izv. Math. 64:6 (2000), 1217–1269 ([M]). These are read from the rendered pages
(not the garbled text extraction). Page numbers are the journal's. `κ ∈ {1, 2}` (`κ = 1` iff
`K ⊆ ℝ`); in Lean `chi`.

## §1–§2 (pp. 1218–1219) — the statements ✅ (match our Lean definitions)

* (1.3) `B = max{1, max{|b_j| A_j / A_n : 1 ≤ j ≤ n}}`; (1.4) `B* = max{|b₁|, …, |bₙ|}`.
* Global: `ln α₁, …, ln αₙ` are arbitrary fixed **non-zero** values of the logarithms.
* (2.1) `A_j ≥ max{D h(α_j), |ln α_j|}`; `Ω = A₁ ⋯ Aₙ`.
* (2.2) `C(n) = C(n, κ) = 16/(n! κ) · eⁿ (2n + 1 + 2κ)(n + 2)(4(n + 1))^{n+1} (en/2)^κ`,
  `C₀ = ln(e^{4.4n+7} n^{5.5} D² ln(eD))`, `W₀ = ln(1.5 e B D ln(eD))`.
* Theorem 2.1: `ln α_j` linearly independent over `ℤ`, `bₙ ≠ 0` ⇒ `ln|Λ| > −C(n) C₀ W₀ D² Ω` (2.3).
* Theorem 2.2: `ln α₁, …, ln α_r` independent over `ℤ` (some `1 ≤ r ≤ n`); (2.1) for `j ≤ r`;
  (2.4) `A_j ≥ max{D h(α_j), |ln α_j|, 0.16}` for `j > r`, and for `j = n` when `bₙ = 0`;
  `Λ ≠ 0` ⇒ `ln|Λ| > −C(n) max{1, n/6} C₀ W₀ D² Ω` (2.5).
* Corollary 2.3: `Λ ≠ 0`, all `A_j` by (2.4), `B` by (1.3) ⇒
  `ln|Λ| > −C₁(n) D² Ω ln(eD) ln(eB)`, `C₁(n, κ) = min{(1/κ)(en/2)^κ 30^{n+3} n^{3.5}, 2^{6n+20}}`
  (2.6); `B` may be replaced by `B*`.

## §4 — lattices (pp. 1222–1225)

* **Prop. 4.1** (Minkowski II, Cassels Ch. 8 Thm 5): norm `‖·‖` on a Euclidean space, lattice
  `Mₙ` of rank `n`, successive minima `λ₁ ≤ ⋯ ≤ λₙ` attained at `v₁, …, vₙ`,
  `M'ₙ = ⟨v₁, …, vₙ⟩_ℤ`:
  `(1/n!) 2ⁿ [Mₙ : M'ₙ] Volₙ Mₙ ≤ λ₁ ⋯ λₙ Volₙ W(‖·‖) ≤ 2ⁿ Volₙ Mₙ`.
* **Lemma 4.2** (Mahler): `Mₙ` has a basis with `‖e₁‖ ⋯ ‖eₙ‖ Volₙ W(‖·‖) ≤ 2^{1−n} n! Volₙ Mₙ`.
* **Lemma 4.3** (= [8] Thm 2, Matveev 1993): norm `‖·‖` on a Euclidean space `V`, vectors `v_j`
  with `0 < ‖v_j‖ ≤ A_j`, `M = ⟨v₁, …, vₙ⟩_ℤ` a lattice of rank `r < n`. Then there are `n − r`
  independent relations `Σ_j m_{i,j} v_j = 0` (`m_{i,j} ∈ ℤ`) with
  `∏_{i=1}^{n−r} max_j{|m_{i,j}| A_j} ≤ (n choose r)^{1/2} · B(‖·‖, r)/Vol_r M · A₁ ⋯ Aₙ` (4.1),
  and for `r = n − 1`: `|m_j| A_j ≤ B(‖·‖, r)/Vol_r M · A₁ ⋯ Aₙ` (4.2), where
  `B(‖·‖, r) = sup{Vol_r⟨e₁, …, e_r⟩_{[0;1]} : e_j ∈ V, ‖e_j‖ ≤ 1}`.
* (4.3) weighted max-norm `|m|_A = max_j |m_j| A_j`; `‖·‖` = sum-norm (weights `A_j` unless stated).
* **Lemma 4.4**: `A₁, …, Aₙ > 0`, `A₁ ≤ ⋯ ≤ A_{n−1}`, `x_i ∈ ℤⁿ` independent with `‖x_i‖_A ≤ X_i`
  (`i = 1, …, ν ≤ n`), `b ∈ ℤⁿ`, `bₙ ≠ 0`, dependent on them over `ℤ`. Then
  `m₀ b = m₁ x₁ + ⋯ + m_ν x_ν` non-trivially with
  `|m₀| ≤ X₁ ⋯ X_ν / (A₁ ⋯ A_{ν−1} Aₙ)` and `|m_j| X_j ≤ ν |b|_A · X₁ ⋯ X_ν / (A₁ ⋯ A_{ν−1} Aₙ)`.
  With max-norms `|x_i|_A ≤ X_i` instead: multiply both bounds by `ν^{ν/2}` and drop the `ν`
  in the second. (Proof: Cramer's rule, Hadamard.)
* `Vol_r W(‖·‖₂) = π^{r/2}/(r/2)!`, `(x)! = Γ(x + 1)`.

## §5 — heights (pp. 1225–1229)

* `h(α) = (1/D) Σ_σ max{0, ln|α|_σ} = (1/(2D)) Σ_σ |ln|α|_σ|`; extended log height
  `H_ϑ(α) = max{(Dϑ/κ) h(α), max_{σ ≤ κ} |ln α^{(σ)}|}`, and `H_κ(α) = max{D h(α), |ln α|}`.
* **Prop. 5.1** (= [5] Thm 6.2, Matveev 1999): `v₁, …, vₙ` independent in `M_κ(K)`,
  `N = [Mₙ : M'ₙ]`: `H*_ϑ(v₁) ⋯ H*_ϑ(vₙ) ξ₀* max{6, n − 1, (D/κ) ln(4.64 D/κ)} > N`,
  `ξ₀* = (2 + 1/(2ϑ))ⁿ (e^{n/(1+4ϑ)} n)^κ`. Used as
  (5.1) `A₁ ⋯ Aₙ ξ₀(n) (D/N) ln(e^{4+n} D) > 1` (independent logs),
  `ξ₀(0) = 1, ξ₀(1) = 1.5, ξ₀(ν) = 3.1^ν ν^κ / κ (ν ≥ 2)`; (5.2) `A₁ ⋯ A_ν ξ₀(ν) D ln(e^{4+ν} D) > 1`.
* **Prop. 5.2** (= [11] Cor. 4, Matveev 1996): `α ∈ K*`, `deg α = d > 1` ⇒
  `max{d h(α), |ln α|} ≥ 8/(9 d ln(2.2 d))`. Rewritten (5.3): `1/A_j ≤ 1.5 D ln(eD)` (also for
  `D = 1`).
* (5.4) `‖v‖₂² = Σ^{(*)} y_σ² + Σ_σ x_σ²`.
* **Lemma 5.3**: on `E_κ(K)` with `‖·‖ = H_κ(·)` and (5.4) with `k` terms `y_σ²`:
  `B(‖·‖, r) ≤ (k + 2)^{r/2}`; for `K ≠ ℚ` every `r`-dim lattice `M ⊆ M_κ(K)` has
  `Vol_r M ≥ π^{r/2}/(r/2)! · ((9/8) D^{3/2} ln(eD))^{−r}` (5.5); for `K = ℚ`,
  `Vol_r M ≥ P₁ ⋯ P_r` (5.6) (`P_i` = logs of successive primes, `π` inserted as `P₁₀`; removed
  for `ℚ⁺`); for `K ≠ ℚ, k ≤ 1` and for `ℚ⁺, k = 0`:
  `B(‖·‖, r)/Vol_r M ≤ 2.2 (r/2)! (3/π)^{r/2} ((9/8) D^{3/2} ln(eD))^r` (5.7). Proof in §22.

## §6 — Liouville (pp. 1230–1231)

* **Lemma 6.1** (= [1] Lemma 13.1): `Λ ∉ 2πiℤ` ⇒ `|e^Λ − 1| ≥ 2^{1−D} e^{−nBAₙ}`.
* Lemma 6.2: Theorem 2.1 holds for `|Λ| ≥ 0.001`; Lemma 6.3: holds for `n = 1`.
* (6.1) `B ≥ 0.99 (1/n) C(n) D² A₁ ⋯ A_{n−1} C₀ W₀`; (6.2) `B ≥ 1.98 C(n) C₀ D / (n ξ₀(n−1))`;
  (6.3) `W₀ ≥ 2.25n + 1.5 ln n + 13 + 2 ln D`; (6.4) `A₁ ⋯ A_{n−1} ≤ B (0.99 (1/n) C(n) D² C₀ W₀)^{−1}`.

## §7 — inductive assumption (pp. 1231–1233)

* (7.2) `Z_i ∈ ℤⁿ` independent, primitive `m₀, …, m_r`, `m₀ ≠ 0`, `m₀ b = Σ m_i Z_i`;
  (7.3) `‖Z₁‖_A ⋯ ‖Z_r‖_A ≤ (1/2)(4e²)^{n−r} A₁ ⋯ Aₙ`.
* Lemma 7.1: then Theorem 2.1 for `n` follows from it for `r < n`. Uses
  `C(n)/C(n−1) > 4e(1 + 1/n)^{n+2} > 4e²(1 + 1/n)`.

## §21 — corollaries (pp. 1263–1266)

* `r = 1`: `ln α_j = ±m_j ln α`, `A = H_κ(α) ≤ min A_j`, `|Λ| ≥ |ln α|`, `|Λ| ≥ exp(−D ln 2 − A)`.
* `r = n`, `bₙ = 0` (21.1): `−ln|Λ| ≤ C(n−1) C₀ D² A₁ ⋯ A_{n−1} ln((1.5 D ln(eD))² e B Aₙ)`.
* (21.2) `A₁ ⋯ Aₙ ξ₀(r) 0.16^{r−n} D ln(e^{n+4} D) ≥ 1`; (21.3) `B ≥ B₀ = 0.16ⁿ C(n) C₀ D / n`.
* `B' = |b'|_A / A_r`, `W₀' = ln(1.5 e B' D ln(eD))`; **Lemma 21.1** (`1 < r < n`, (2.4), (6.1)):
  `W₀' ≤ (3/4) n ln(1.5 e B Aₙ D ln(eD))` (21.4).
* (21.5) `∏_{i=1}^{n−r} |m_i|_A ≤ 2.2 · 3^{r/2} (n choose r)^{1/2} ((9/8) D^{3/2} ln(eD))^r (r/2)!/π^{r/2} · A₁ ⋯ Aₙ
  ≤ 4 √n (nR)^{r/2} A₁ ⋯ Aₙ`, `R = D³ ln²(eD)`.
* (21.6) `|z₀| ≤ n^{(n−r)/2} |m₁|_A ⋯ |m_{n−r}|_A / (A_{r+1} ⋯ Aₙ)`.
* Final: `2nε₁ C(n) + (3/(4·0.16)) n C(n−1) ≤ (1/6) n C(n)`; (21.7)
  `2 C(n, κ) C₀(n, D) min{1, n/6} ≤ C₁(n, κ) ln(eD)` for `n ≥ 2` (the PDF prints `min`; with
  `max{1, n/6}` from (2.5) it is what we proved in `two_Cn_le_C1`, a stronger inequality).

## §3 — conventions used in §§8–20 (pp. 1220–1221)

* `χ̃(ū) = (χ₁, …, χ_{n−1})`, `χ_j = u_j bₙ − uₙ b_j`; `∂^{m̃}(Y^ū) = χ̃(ū)^{m̃} Y^ū`.
  Lemma 3.1: polynomials `f(z, m)`, `g(z, m)` of degree `m` express each other linearly.
* WLOG `A₁ ≤ ⋯ ≤ A_{n−1}`. If `κ = 1`, WLOG `α_j > 0` with real logarithms (`|Λ| ≥ |Λ'|` for
  `α'_j = |α_j|`). Terms with `α_j = ±1` (then `A_j ≥ π`) are omitted. `αₙ = ±1` is treated like
  `bₙ = 0`.

## §8 — generalized binomial polynomials (pp. 1233–1235)

* `Δ(z, 0) = 1`, `Δ(z, k) = z(z + 1)⋯(z + k − 1)/k!`. For `H ∈ ℕ`:
  `Δ(z, l, H) = Δ(z, H)^λ Δ(z, h)`, `l = λH + h`, `0 ≤ h ≤ H` (independent of the representation).
  `deg Δ(z, l, H) = l`.
* **Lemma 8.1** (= [13]): `H, L₀ ∈ ℕ`, `m₀, L' ∈ ℕ₀`, `L₀ = L'H + H₁`, `0 ≤ H₁ ≤ H`, `d₀(m₀)` the
  lcd of `(1/m!) Δ^{(m)}(x, l, H)`, `x ∈ ℤ`, `0 ≤ l ≤ L₀`, `0 ≤ m ≤ m₀`. Then
  `d₀(m₀) ≤ H!^{L'} H₁! (2.8361 e (m₀ + L' + 1)/L₀)^{L₀}` (8.1) and
  `d₀(m₀) ≤ exp(1.03883 H m₀)` (8.2). Only (8.2) is used.
* Arguments are taken in `x ∈ (1/K)ℤ`, `K = 2^t`, and `Δ(Kx, l, H)` is used; `Π(K, l) = 2^l`.
* **Lemma 8.2**: `H ∈ ℕ`, `z, c ∈ ℂ`, `c ≠ 0`:
  `|(1/(τ! m!)) c^{−m} Δ^{(m+τ)}(cz, l, H)| = δ(l, m, τ) (e(1 + |c|(|z| + 1)/H))^l` with
  `Σ_{l ≥ 0} Σ_{m+τ ≤ l} δ(l, m, τ) ≤ (e/(e − 1)) e^{H/e}` (8.3).
* **Lemma 8.3**: `x, y ∈ ℂ^J`, `m ∈ ℕ₀^J`, `‖m‖ ≤ M ≤ μ`, `μ ≥ 1`, `γ₀ ≥ ‖m‖ + ‖x‖ + ‖y‖ > 0`
  (sum-norms). Then
  `𝒟 = Σ_t (1/t!^𝟏) |x^t| · |Δ(y, m)| ≤ γ₀^M / M!` and
  `(γ₀/μ)^{μ−M} 𝒟 ≤ (1.1/√(2πμ)) (eγ₀/μ)^μ` (8.4), with the sum over `t ∈ ℕ₀^J`,
  `‖t‖ = M − ‖m‖`. The proof uses `f(μ) = ½ ln(2πμ) + M ln μ − μ − ln M! < ln 1.1` (8.5), with the
  maximum at `μ = M + ½`, and Stirling.

## §9 — auxiliary functions (pp. 1235–1237)

* `𝓕_s(Y) = Σ^{(s)}_{l ∈ L_s} P_s(Y₀, l) Y^l` (9.1), `s = 0, …, S`, with
  `P_s(z, l) = Σ_{l₀=0}^{L₀} p(l') Δ(2^{S−s} z, l₀, H)`, `p(l') = p(l₀, …, lₙ) ∈ K`, and
  `deg_{Y₀} 𝓕_s ≤ L₀`.
* `L_S ⊆ 2^{−1}L_{S−1} ⊆ ⋯ ⊆ 2^{1−S}L₁ ⊆ 2^{−S}L₀` (9.2).
* `F_s(x, m̃') = ∂̃^{m̃'} 𝓕_s(x, α₁^x, …, αₙ^x) = Σ^{(s)} P_s^{(m₀)}(x, l) χ̃^{m̃}(l) ᾱ^{lx}` (9.3).
* Substitution: `αₙ^{lₙ z} ≈ exp(−(b̃·ln α̃) z lₙ/bₙ)` (9.4), giving
  `𝒢_s(z) = Σ^{(s)} P_s(z, l) α̃^{χ̃(l) z/bₙ}`.
* Goal: `F_s(x, m̃') = 0` for `x ∈ 𝒳_s`, `‖m̃'‖ ≤ M_s` (9.5).
* Fractional exponents: `l = v_s + λ ∈ L_s`, `λ ∈ (1/N)ℤⁿ` (9.6).
* `w_s` with `l − w_s ∈ (2^s N)^{−1} ℤⁿ` for `l ∈ L_s`, and `|w_{s,j}| ≤ 2^{−1−s} N^{−1}` (9.7).
* `Φ_s(x, m̃') = Σ^{(s)} Σ_{l₀=0}^{L₀} a_s(l'; x, m̃') p(l')`, where
  `a_s(l'; x, m̃') = d₀(m₀) 2^{−(S−s)m₀} (1/m₀!) Δ^{(m₀)}(2^{S−s}x, l₀, H)
    · Δ(2^s N χ̃(l − w_s), m̃) ᾱ^{λx}` (9.8).
  Then `Φ_s(x, m̃') = 0`, `x ∈ 𝒳_s`, `‖m̃'‖ ≤ M_s` (9.9).
* `Ψ_s(z, m̃') = Σ^{(s)} Σ_{l₀} p(l') 2^{−(S−s)m₀} (1/m₀!) Δ^{(m₀)}(2^{S−s}x, l₀, H)
    · d₀(m₀) Δ(2^s N χ̃(l − w_s), m̃) α̃^{χ̃(λ) z/bₙ}` (9.10).

## §10 — the set of multipowers (pp. 1237–1239)

* `a_j ∈ 𝓔_κ` are the images of `α_j`. `M'ₙ = ⟨a₁, …, aₙ⟩_ℤ` and
  `Mₙ = ⟨a₁, …, aₙ⟩_ℝ ∩ M_κ(K)`. In the multipower space these correspond to `𝓜'ₙ = ℤⁿ` and `𝓜ₙ`.
  `N = [Mₙ : M'ₙ] = [𝓜ₙ : 𝓜'ₙ]`, `Volₙ 𝓜ₙ = 1/N`.
* A basis `e₁, …, eₙ` of `Mₙ`, with `𝒜` the integer matrix of the `a_i` in it: `N = |det 𝒜|`, and
  `λ(μ) = μ 𝒜^{−1}` (10.1), `N λ(μ) ∈ ℤⁿ`.
* `𝒲`: `|w_j| ≤ L/(2A_j)` (10.2); then `sup |w·ln α| ≤ η₀^{−1} L`, `η₀ = 2/n`.
  `𝒲₀`: also `|w·ln α| ≤ η^{−1} L`, `η = e^{1+(n+0.53)/κ}` (10.3).
* [1] Lemma 5.1: `Volₙ 𝒲₀ ≥ (η/η₀)^{−κ} Volₙ 𝒲 = (½nη)^{−κ} Lⁿ/Ω`.
  Blichfeldt ([7] Ch. 3 Thm 1): `|𝒲₀ ∩ (𝓜ₙ + v₀)| > Volₙ 𝒲₀/Volₙ 𝓜ₙ ≥ (½nη)^{−κ} (N/Ω) Lⁿ`.
* `|L₀| = [(½nη)^{−κ} (N/Ω) Lⁿ] + 1` (10.4), `v₀ ∈ L₀ ⊆ 𝒲₀`.
* `v_s = 2^{−s} v₀`, `L_s = 2^{−s} L₀ ∩ (𝓜ₙ + v_s)` (10.5), and `2L_{s+1} ⊆ L_s`.

## §11 — the continuation scheme (pp. 1239–1241)

* `c₁ = 2(n + 1)(1 + ε₀)`, `M₀ = [C₀ξω]`, `T_s = [2^{−s} C₀ξω/c₁]`, `M_{s,ν} = M_s − νT_s`
  (`ν = 0, …, n`), `M_{s+1} = M_s − (n + 1)T_s` (11.1).
* `M_{S,n} ≥ C₀ξω + T_S − 1 − Σ*_s 2^{−s} C₀ξω/(2(1 + ε₀)) ≥ ε₀C₀ξω/(1 + ε₀)` (11.2).
* `X_s = ⌈2DG/(T_s + 1)⌉` (11.3). The point sets are
  `𝒳_{0,0} = {0, ±1, …, ±X₀}`, `𝒳_{s,0} = {±1, ±3, …, ±(2X_s − 1)}` (`s > 0`),
  `𝒳_{s,ν} = {0, ±1, …, ±2^ν X_s}` (`1 ≤ ν ≤ n`) (11.4).
* `2^{ν+2} DG ≤ |𝒳_{s,ν}|(T_s + 1) ≤ 2^ν(4DG + 3T_s + 3)` (11.5).
* `F_s(x, m̃') = 0`, `x ∈ 𝒳_{s,ν}`, `‖m̃'‖ ≤ M_{s,ν}` (11.6). The double induction goes
  `(s, ν) → (s, ν + 1)` (§17) and `(s, n) → (s + 1, 0)` (§18).

## §12 — the parameters (pp. 1242–1244)

* `η = e^{1+(n+0.53)/κ}`, `ξ = (8/n!)(n + 2.1)(2(n + 1))^{n+1} (½nη)^κ`;
  `ε₀ = 3n³/ξ`, `ε₁ = ξ₀(n)/(2ξ)`, `ε₂ = (4(n + 1)(2.25n + 1.5 ln n + 13))^{−1}`.
* `C₀ = C₀(N) = ln(e^{4.4n+7} n^{5.5} N D² ln(eD))`, `W₀ = W₀(N) = ln(1.5eBND ln(eD))`.
  `γ = C₀(1)W₀(1)N/(C₀(N)W₀(N))`, `ω = (γ/N) DΩ`, so `C₀(N)W₀(N)ω(N, γ) = C₀(1)W₀(1)ω(1, 1)`.
* `S = ⌈log₂(0.5 e^{−3} n² ξ N D ln(eD))⌉`, `G = C₀W₀ξω`, `c₁ = 2(n + 1)(1 + ε₀)`,
  `M₀ = [C₀ξω]`, `T_s = [2^{−s} C₀ξω/c₁]`, `X_s = ⌈2DG/(T_s + 1)⌉`,
  `L = C₀ξω/c₁`, `L₀ = [W₀ξω]`, `H = [0.96 ln(1.5BND ln(eD))]`. In Lemmas 8.1–8.2,
  `K = c = 2^{S−s}`.
* Estimates:
  * `1 ≤ γ ≤ N`;
  * `ε₁ ξω min{C₀, W₀} ≥ 1` (by (5.1));
  * `W₀ > C₀/2` (by (6.2)), `2c₁W₀ε₂ > 1`;
  * asymptotically:
    * `ξ = (2e²)ⁿ n^{κ+1.5} O(1) > 1.2·10⁵`;
    * `M₀ ≥ 2ξ/ξ₀(n) > 1.3·10⁴`;
    * `NL/A_j ≥ 2ξ/(2(n + 1)ξ₀(n − 1)) > 2.8·10⁴`;
    * `ε₀ = (2e²)^{−n} n^{1.5−κ} O(1) < 2·10⁻⁴`;
    * `ε₁ = (2e²/3.1)^{−n} n^{−1.5} O(1) < 10⁻⁴`;
    * `ε₂ = O(n^{−2}) < 5·10⁻³`.
* **(12.1)** (verified "for small `n` directly, for large `n` asymptotically"):
  * `2(n + 2)((2n + 1)/κ + 2) > e^{0.53}(n + 2.1)((2n + 1)/κ + 2 + 1/η + nε₁)(1 + 2ε₂)`;
  * `n + 2.1 > (1 + 2ε₂)((1 + ε₀)(1 + nε₁))^{n+1}(n + 2 + 2nε₂ + 3nε₁)`.
* `R_{s,ν} = 2^s η |𝒳_{s,ν}|(T_s + 1)/L`.
* **Assumption (12.2)**: `ln|Λ| < −2^{n+1}((2n + 1)/κ + 2 + 1/η + nε₁) ξ D ω C₀ W₀`. By (12.1)
  this contradicts (2.3), so it is enough to refute (12.2).
* Example: `M₀ + n ≤ ((1 + nε₁)ξ)(C₀ω) ≤ e^{0.7C₀} e^{C₀ω/e} ≤ e^{0.7C₀ε₁ξωW₀} e^{C₀ω/e} ≤ e^{ε₁G}`.
  Similarly for `L₀, L, L/A_j, G, X₀, 2^S`. WLOG `K = ℚ(α₁, …, αₙ)`.

## §13 — Siegel's lemma (pp. 1244–1245)

* Weights `𝒬 = {q_{j,σ}}`, with `q_{j,σ} = q_{j,τ}` for conjugate `σ, τ`,
  `q_{j,σ} = (Norm 𝔭_σ)^{l_{j,σ}}` for `σ > D`, and `q_{j,σ} = 1` for almost all `σ`; `𝒬'` are the
  reciprocals.
  `‖a‖^{(σ)}_{𝒬'} = (Σ_j |a_j|²_σ q²_{j,σ})^{1/2}` (`σ ≤ D`),
  `‖a‖^{(σ)}_{𝒬'} = max_j |a_j|_σ q_{j,σ}` (`σ > D`), `‖a‖_{𝒬'} = (∏_σ ‖a‖^{(σ)}_{𝒬'})^{1/D}`.
* **Lemma 13.1** (= [8] Thm 3). `q_j = (∏_σ q_{j,σ})^{1/D}`, `q = (q₁ ⋯ q_J)^{1/J}`. A system
  `a_i · p = 0` (`1 ≤ i ≤ I`) of rank `r ≤ I < J` has a solution `p ∈ K^J ∖ 0` with
  `‖p‖_𝒬 ≤ γ (q^{−J} ∏_{i=1}^{I} max{q, ‖a_i‖_{𝒬'}})^{1/(J−I)}` (13.1).
  * One may take `γ = 1` if `r = 0` or `r = I = J − 1`.
  * One may take `γ = 2ρ_{(J−I)D} |Δ(K)|^{1/(2D)}/√D` if `r = I < J − 1`, where `ρ_m` is the
    radius of the `m`-ball of volume 1.
  * One may always take `γ = √J |Δ(K)|^{1/(2D)}` (13.2).
  * Remark 13.1: the factor 0.5 of [8] is dropped (it is needed only for `J > 68`).
* **Lemma 13.2**: if `γ_j = δ_j ε_j`, then
  `‖{γ_j}‖^{(σ)}_{𝒬'} ≤ exp(h^{(σ)}({δ_j})) ‖{ε_j}‖^{(σ)}_{𝒬'}` and
  `‖{γ_j}‖_{𝒬'} ≤ exp(h({δ_j})) ‖{ε_j}‖_{𝒬'}`; also `|a·p|_σ ≤ ‖a‖^{(σ)}_{𝒬'} ‖p‖^{(σ)}_𝒬` (13.3).
* §5: `h^{(σ)}({β_j}) = ln max_j |β_j|_σ`, `h({β_j}) = (1/D) Σ_σ h^{(σ)}`;
  `h^{(σ)}(ᾱ, 𝒲) = sup{w · ln|ᾱ|_σ : w ∈ 𝒲}`, `h(ᾱ, 𝒲) = (1/D) Σ_σ h^{(σ)}(ᾱ, 𝒲)`.
  Lemma 5.4 (= [1] Lemma 3.2): (i) monotone, (ii) `h(ᾱ, r𝒲) = r h(ᾱ, 𝒲)`, (iii) additive under
  Minkowski sums, (iv) `h(ᾱ, {v}) = 0`, (v) translation invariant, (vi) independent of the field.

## §14 — the discriminant (p. 1246)

* **Lemma 14.1** (= [1] Lemma 6.2; stated by Yu with reference to a letter of Masser): `K = ℚ(α₁, …, αₙ)` ⇒
  `ln|Δ(K)| ≤ D ln D + 2D(D − 1) max_j h(α_j)`.
* **Lemma 14.2**: `(1/(2D)) ln|Δ(K)| ≤ 0.3ε₁G`, via
  `0.3ε₁G ≥ (0.25 + 0.05) ½ 3.1ⁿ n^κ (D/κ) Ω C₀ W₀ ≥ ½ ln D + max A_j`.

## §15 — the initial auxiliary function (pp. 1246–1250)

* Unknowns `p(l')`, `l' = (l₀, l)`, `0 ≤ l₀ ≤ L₀`, `l ∈ L₀`: `J = (L₀ + 1)|L₀|`. Equations
  `(x, m̃')`, `x ∈ 𝒳₀`, `‖m̃'‖ ≤ M₀`: `I = (2X₀ + 1) binom(M₀ + n, n)`.
* Weights `q_σ(l') = e^{C₀(L₀−l₀)}` (`σ ≤ D`), `1` (`σ > D`) (15.1); `q = e^{C₀L₀/2}` (15.2).
* Lemma 8.3 is applied with `μ = C₀ξω`, `γ₀ = C₀ξωBN 1.5D ln(eD)` (15.3), and
  `x_j = (1/bₙ)(bₙl_j − b_j lₙ) ln α_j`, `y_j = 2^s N(bₙ(l_j − w_{s,j}) − b_j(lₙ − w_{s,n})) ∈ ℤ`.
  Estimates:
  * `|x_j| ≤ ½L(1 + B)`;
  * `‖x‖ + ‖y‖ ≤ (n − 1)BNL(1/1.5 + 1/(1.5B) + 1 + max_j 1/(NL/A_j)) 1.5D ln(eD)`;
  * `M₀ + ‖x‖ + ‖y‖ ≤ BNC₀ξω 1.5D ln(eD) = γ₀`;
  * `d₀(m₀) ≤ e^{1.04H(μ−M)} ≤ (γ₀/μ)^{μ−M}`;
  * `d₀(m₀)(M + ‖x‖ + ‖y‖)^M/M! ≤ (1.1/√(2πμ))(eγ₀/μ)^μ ≤ 0.01e^G` (15.4).
* **Lemma 15.1**: `s ≤ S`, `‖m̃'‖ ≤ M₀`, `x ∈ 2^{s−S}ℤ`, `|x| ≤ R_{s,ν}` ⇒
  `‖a_s(x, m̃')‖_{𝒬'} ≤ 0.02 exp((1/D) 2^{−s} L n|x| + 2G + nε₁G)` (15.5). In the proof:
  * `h^{(σ)}{α, x(L_s − v_s)} ≤ Σ_j max_± {x(±2^{−s}L/(2A_j) − v_{s,j}) ln|α_j|_σ}` (15.6);
  * `d₀(m₀)|Δ(2^sNχ̃(l − w_s), m̃)| ≤ 0.01e^G`;
  * `Σ_{l₀} δ(l₀, m₀, 0) ≤ 1.6e^{H/e} ≤ 1.6e^{0.4ε₁G}`;
  * `J ≤ (2(1 + ε₁)(½nη)^{−κ}(ξ/c₁)(20nξ/ξ₀e)ⁿ/(2c₁W₀)^{n−1} γD)(eC₀W₀ωξ₀/(20n))ⁿ
    ≤ e^{(n−0.6)C₀} e^{0.1ε₁G} ≤ e^{(n−0.5)ε₁G}` (15.7), "verified numerically", using
    `2c₁W₀ > 1/ε₂`.
* **Lemma 15.2**: (9.9) for `s = 0` has a solution `p ∈ K^J ∖ 0` with `‖p‖_𝒬 ≤ e^{nε₁G}`.
  * `I ≤ 4c₁DW₀(1 + ¼ε₂)(1/n!)(C₀ξ(1 + nε₁)ω)ⁿ` (15.8).
  * `J > W₀γDξ(½nη)^{−κ}(C₀ξω/c₁)ⁿ` (15.9).
  * `Π = ∏ max{q, ‖a_i‖} ≤ exp(IG(n + (3/2)nε₂ + 2 + nε₁))`.
  * Claim `q^J ≥ Π`. The ratio `ln Π/(J ln q)` is at most
    `(8/n!)(1 + 2ε₂)(n + 2nε₂ + 2 + nε₁)(½nη)^κ((1 + nε₁)c₁)^{n+1}/(ξγ) ≤ 1`, by the choice of
    `ξ` and (12.1).
  * The coefficient of `ε₁G` in the bound is `(n − 0.5)/2 + 0.3 < n`.

## §16 — interpolation (p. 1250)

* `Q(z) = ∏_{x∈𝒳} (z − x)^{T+1}`; `f = f₁ + f₂` with
  `f₁(z) = (1/2πi) ∫_{Γ(0,R)} (Q(z)/Q(ζ)) f(ζ) dζ/(ζ − z)` and
  `f₂(z) = Σ_{x∈𝒳} Σ_{τ≤T} (f^{(τ)}(x)/(2πi τ!)) ∫_{Γ(x,r)} (Q(z)/Q(ζ))(ζ − x)^τ dζ/(ζ − z)` (16.1),
  where `Γ(x, r)` is clockwise and `Γ(0, R)` anticlockwise.
* **Lemma 16.1** (= [1] Lemma 9.1). `T ≥ 0`, `𝒳 ⊆ ℝ` a symmetric arithmetic progression with
  difference `δ > 0`, `z ∈ ℝ ∖ 𝒳`, `z₀ = max{|z|, ½δ|𝒳|}`,
  `r = ½ min{δ, min_x |z − x|}`. Then:
  * if `|ζ| > z₀`, `|Q(z)/Q(ζ)| ≤ (z₀/|ζ|)^{|𝒳|(T+1)}` (16.2);
  * if `ζ ∈ Γ(x, r)`, `|Q(z)/Q(ζ)| ≤ (2ez₀/(δ|𝒳|))^{|𝒳|(T+1)}` (16.3).

## §17 — extrapolation (pp. 1251–1253)

* Induction on `ν` for fixed `s`: `Φ_s(x, m̃') = 0`, `x ∈ 𝒳_{s,ν}`, `‖m̃'‖ ≤ M_{s,ν}` (17.1).
  It suffices that `∏_σ |Φ_s(z, m̃')|_σ < 1` for `z ∈ 𝒳_{s,ν+1}` (17.2), since `Φ_s(z, m̃') ∈ K`
  for `z ∈ ℤ`.
* `σ > κ`: bound by (13.3), (15.5), Lemma 15.2. `σ ≤ κ`: interpolation with
  `f(ζ) = Ψ_s(ζ, m̃') ᾱ^{v_s z} ∏_{σ>κ} |Φ_s(z, m̃')|_σ^{1/κ}` (17.3).
* Error of (9.4): `|ᾱ^{lζ} − α̃^{χ̃(l)ζ/bₙ}| = |e^{−Λζlₙ/bₙ} − 1|·|ᾱ^{lζ}|
  ≤ |ᾱ^{lζ}|·1.1|Λζlₙ| ≤ |ᾱ^{lζ}| e^{1.1ε₁G}|Λ|` (17.4), using
  `1.1|ζlₙ| ≤ R_{s,ν}2^{−s}L/Aₙ = η|𝒳_{s,ν}|(T_s + 1)/Aₙ`.
* `∏_σ |Φ_s(z, m̃')|_σ^{1/κ} = f(z) + Δ₀ = J₁ + Δ₁ + J₂ + Δ₂ + Δ₀` (17.5).
* `(1/τ!)Ψ_s^{(τ)}(x, m̃')` is given by (17.6). By Lemma 3.1 and induction, `J₂ = 0`. Also
  `d₀(m₀) Σ_{‖τ̃‖ ≤ M₀−m₀} |Δ(χ̃(l − w_s), m̃)(χ̃(l)/bₙ)^{τ̃}(ln α̃)^{τ̃}(τ̃!)^{−1}| ≤ 0.01e^G`.
* The exponential part is `(1/κ)2^{−s}Ln|z| ≤ (1/κ)2^{−s}Ln 2^{ν+1}X_s`. In `J₁` there is a factor
  `exp(η^{−1}2^{−s}L|ζ|)` by (10.3). For `z ∈ 𝒳_{s,ν+1}`, `z₀ ≤ |𝒳_{s,ν}|`.
* **(17.7)**, with `|ζ| = R = R_{s,ν}`:
  `ln(8|J₁|) ≤ (1/κ)(2^{ν+1}X_s)(2^{−s}L)n + (D/κ)(2 + nε₁)G + η^{−1}2^{−s}LR_{s,ν}
    + |𝒳_{s,ν}|(T_s + 1) ln(|𝒳_{s,ν}|/R_{s,ν})
  ≤ (1/κ)|𝒳_{s,ν}|(T_s + 1)n + (D/κ)2.1G − |𝒳_{s,ν}|(T_s + 1) ln(e^{(n+0.53)/κ}(T_s + 1)/(2^{−s}L))
  ≤ (1/κ)|𝒳_{s,ν}|(T_s + 1)(n + ¼·2.1 − (n + 0.53)) < 0`.
  So `|J₁| < 1/8`, and by (17.4) and (12.1) `|Δ₁| ≤ 2|J₁| < 1/4`.

## §18 — division of the argument (pp. 1253–1256)

* From `(s, n)` to `(s + 1, 0)`: first `F_s(x/2, m̃') = 0` for `‖m̃'‖ ≤ M_{s+1}`,
  `x ∈ 𝒳_{s+1,0}` (18.1).
* **Lemma 18.1**: `K` contains a `p`-th root of unity ⇒ the numbers `ϑ_j` of a basis `e_j` of `Mₙ`
  satisfy `[K(ϑ₁^{1/p}, …, ϑₙ^{1/p}) : K] = pⁿ`. The proof is by induction on `K_j`. If
  `[K_{j+1} : K_j] < p`, then `ϑ_{j+1} = ϑ₁^{r₁} ⋯ ϑ_j^{r_j} α^p` ([15] Lemma 3), contradicting
  the fact that `e_j` is a basis. It is used with `p = 2`.
* `ᾱ^λ = ϑ^μ`, `λ = μ𝒜^{−1}` (18.2). Put `x = 2y + 1`, `μ = 2τ + δ`, `δ ∈ {0,1}ⁿ`. Then
  `0 = Σ_δ (Σ_τ P_s^{(m₀)}(x/2, l) χ̃^{m̃}(l) ϑ^{τx+δy}) ϑ^{δ/2}` (18.3). The `ϑ^{δ/2}` are
  `K`-independent, so each inner sum vanishes, giving (18.4) with `λ ∈ L_{s+1}`.
* (18.1) is proved in `Kₙ` (degree `2ⁿD`) with `z = x/2`, `|z| ≤ X_{s+1}`, `T = T_s`,
  `𝒳 = 𝒳_{s,n}`, `δ = 1`, `r = 1/4`, `z₀ = |𝒳_{s,n}|/2`, `R = R_{s,n}`:
  **(18.5)** `ln(8|J₁|) ≤ … ≤ (D/κ) 2^{n+2} G (n(1 + ε₂) + ¼(2 + nε₁) − (n + 0.53)) < 0`.
* `Δ₂`: majorize `|f^{(τ)}(x)|` for `|x| ≤ 2ⁿX_s`, using (16.3):
  `ln|Q(z)/Q(ζ)| ≤ |𝒳_{s,ν}|(T_s + 1) ln(2e)` (`ν < n`), `… ln(e)` (`ν = n`). Then
  `|Λ|R_{s,n}2^{−s}L/Aₙ < |Λ|e^{1.1ε₁G}`, the sum in `f₂` is at most `4|𝒳| ≤ e^{1.1ε₁G}`, and
  `ln(8|Δ₂|) ≤ (D/κ)2^{n+1}G(1 + 2ε₂)(2n + 1 + 2nε₁ + κ/η + 2κ) + ln|Λ| < 0` by (11.5), (12.1)
  and (12.2). Similarly `|Δ₀| < ½`.

## §20 — proof of the main theorem (pp. 1259–1262)

* **Small `ω`**: if `C₀ω < e^{−3}n²c₁/3`, then `𝓕_S` is a polynomial in `Y₀` with
  `|𝒳_{S,n}|(T_S + 1) ≥ 2^{n+2}G > L₀` zeros, a contradiction. So assume
  `C₀ω ≥ e^{−3}n²c₁/3` (20.1). Then `X_S ≥ 0.5e^{−3}n²c₁ξDW₀`, and `T_S + 1 ≤ 2^{1−S}C₀ξω/c₁`.
* Apply Prop. 19.2 with `ln ϑ_j = (1/N) ln α_j` and:
  * `X' = |𝒳_{S,n}| − 1 ≥ 2^{n+1}⌈0.5e^{−3}n²ξc₁DW₀⌉`, `X'_ν = [X'/(n + 1)]`;
  * `M' = M_{S,n} ≥ ε₀ξC₀ω/(1 + ε₀) = 6n³C₀ω(n + 1)/c₁`, `M'_ν = [M'/(n + 1)]`;
  * `L'₀ = L₀`, `L'_j = [2^{−S}NL/A_j]`.
* Estimates: `X'_ν ≥ 2^{n+1}e^{−3}n²ξDW₀`, `M'_ν + 1 ≥ 6n³C₀ω/c₁`,
  `L'_j ≤ 2^{−S}NL/A_j ≤ (3e³/(n²c₁))C₀ω min{1, 1/(1.5A_j)}` (20.2), hence `L'_j ≤ M'_j`.
  `L'₀ > M' + 1`, `L'₀ ≥ L'_j`; WLOG `L'₀ ≥ L'₁ ≥ ⋯ ≥ L'ₙ`.
* Checking (19.1) for `ν < n`: it suffices that
  `(X'_ν + 1)(M'/(n + 1))^{ν+1} > ((ν + 1)!)² L'₀L'₁ ⋯ L'_ν`. That reduces to
  `ln(3·2^{n+2}n⁵DC₀/(e³(ν + 1)³c₁)) + ν ln(6n⁵/(3e(ν + 1)²)) ≥ 0`. This is concave in `ν`, so it
  is checked at `ν = 0` and `ν = n − 1`.
* Checking (19.1) for `ν = n`:
  `(2^{n+1}n²ξDW₀/e³)(6n³C₀ω/c₁)^ν ≥ e^{2−2n}(n + 1)^2n^{2n} W₀ξω (3e³C₀ω/(n²c₁))ⁿ/(1.5ⁿΩ)`,
  which reduces to `2n²/(e⁵(n + 1)²)·(6n³/e)ⁿ ≥ γ/N`. This holds since `γ ≤ N` and `n ≥ 2`.
* (19.4): `X' ≤ 2^{n+1}e^{−3}n³ξc₁DW₀ ≤ e^{C₀}e^{W₀/e} ≤ e^{2ε₁G}`, and (12.2) gives
  `|Σ b_j ln ϑ_j| = |Λ|/N < e^{−4ε₁G} < 2π/(X' + 1)`. (19.5), (19.6) are "easily verified".
* Conclusion: `A_jL'_j ≤ L'₀`, so WLOG `m₁ = ⋯ = m_ν = 1`. Since `X'_ν = M'_ν` and
  `W₀(M'_ν + ν)/ν ≤ (ν + 1)C₀L'₀`, only (19.8) is needed:
  `(2^{n+1}n²ξDW₀/e³)(6n³C₀ω/c₁)^ν A'₁ ⋯ A'_ν ≤ (ν + 1)! C(ν) W₀ξω (2e³C₀ω/(n²c₁))^ν`.
  Using `binom(n, ν) ≤ n^ν/ν!` and `x! ≤ e x^{x+1/2}e^{−x}`, this gives
  `A'₁ ⋯ A'_ν ≤ (γ/N) g(ν) Ω`,
  `g(ν) = e^{11/2}(ν + 1)ν^{5/4}/(2^{n+3/2}n²) · (4e²ν⁴/(9πn⁸))^{ν/2}` (20.3).
  Finally `g(ν) ≤ ½(4e²)^{n−ν}` (`1 ≤ ν ≤ n`) gives (7.3), contradicting irreducibility.

## §19 — zero estimate (pp. 1256–1259), resolving the [verify] marks of `docs/archive/wuestholz.md`

* Subgroups `H = H_a × H_m ⊆ G_a × G_mⁿ`; `H_m` connected of rank `ν` defined by `Y^l = 1`, `l ∈ M`,
  `M = ⟨v₁, …, v_ν⟩_ℤ ⊆ ℤⁿ` of rank `ν`; `r = rank H = ν + ε` (`ε ∈ {0, 1}` from `H_a`);
  `d(j₁, …, j_ν) = |det(v_{i, j_k})|`; Hilbert coefficients:
  `δ(H; 0, i₂, …, i_r) ≥ d(i₂, …, i_r)` (`r = ν + 1`), `δ(H; i₁, …, i_r) ≥ d(i₁, …, i_r)` (`r = ν`).
* Data: `b = (b₁, …, bₙ)`, `bₙ ≠ 0`; `ϑ₁, …, ϑₙ ≠ 0` algebraic; `∂_j` as (3.1):
  `∂₀ = ∂/∂Y₀`, `∂_j = bₙ Y_j ∂/∂Y_j − b_j Yₙ ∂/∂Yₙ`. Integers `L'₀, …, L'ₙ ≥ 0`;
  `X'₀ ≥ ⋯ ≥ X'ₙ ≥ 0`, `Σ X'_i ≤ X'`; `M'₀ ≥ ⋯ ≥ M'ₙ ≥ 0`, `Σ M'_i ≤ M'`; for all `0 ≤ ν ≤ n`,
  `m ∈ {0,1}^{n+1}`, `‖m‖ = ν + 1`:
  `(X'_ν + 1) · binom(M'_ν + ν + 1 − δ_{ν,n}, ν + 1 − δ_{ν,n}) > (ν + 1)! L'₀^{m₀} ⋯ L'ₙ^{mₙ}` (19.1).
* Cases: (i) `Lie H ⊆ (∂₀, …, ∂_{n−1})` ⇒ `σ = r − 1`, else `σ = r`; (ii) some `x ∈ {1, …, X'}`
  has `(x, ϑ₁^x, …, ϑₙ^x) ∈ H(ℚ̄)` ⇒ `E = 1`, else `E = X'_{r−1} + 1`.
* **Prop. 19.1** (= Wüstholz 1988, Thm 1.1): if `P ≠ 0`, `deg_{Y_j} P ≤ L'_j`, and
  `∂₀^{μ₀} ⋯ ∂_{n−1}^{μ_{n−1}} P(x, ϑ₁^x, …, ϑₙ^x) = 0` for `x = 0, …, X'` and `‖μ'‖ ≤ M'` (19.2),
  then there is a connected algebraic group `H ⊊ G_a × G_mⁿ` (rank `r ≤ n`) with
  `δ(H; i₁, …, i_r) ≤ γ_r L'_{i₁} ⋯ L'_{i_r}` for all `0 ≤ i₁ < ⋯ < i_r ≤ n`,
  `γ_r = r! E^{−1} binom(M'_{r−1} + σ, σ)^{−1}` (19.3).
* Extra hypotheses: `ln ϑ_j` independent over `ℤ`, `|b₁ ln ϑ₁ + ⋯ + bₙ ln ϑₙ| < 2π/(X' + 1)` (19.4),
  `M'₀ + 1 > L'_j` (19.5), `n(n + 1) L'₀ > M'ₙ + n` (19.6).
* **Prop. 19.2**: under (19.1), (19.2), (19.4)–(19.6) there are `1 ≤ ν < n` and independent
  `Z₁, …, Z_ν ∈ ℤⁿ` with `b ∈ ⟨Z_i⟩_ℚ` such that `A'_i = ‖Z_i‖_A = Σ_j A_j |Z_{i,j}|` satisfy
  `(X'_{ν−1} + 1) binom(M'_{ν−1} + ν − 1, ν − 1) A'₁ ⋯ A'_ν ≤ C(ν) max{A^m L'^m}` (19.7) or
  `(X'_ν + 1) binom(M'_ν + ν, ν) A'₁ ⋯ A'_ν ≤ C(ν)(ν + 1) L'₀ max{A^m L'^m}` (19.8), max over
  `m ∈ {0,1}ⁿ`, `‖m‖ = ν`, with `C(ν) = 2^ν (2n/π)^{ν/2} (ν/2)! ν! binom(n, ν)^{1/2}` (19.9).

## References used by the cited inputs (p. 1268–1269)

[1] Matveev, Izv. Math. 62 (1998) 723–772 (part I). [5] Matveev, *On the successive minima of the
extended logarithmic height of algebraic numbers*, Sb. Math. 190 (1999) 407–425. [8] Matveev, *On
linear and multiplicative relations*, Russ. Acad. Sci. Sb. Math. 78 (1994) 411–425. [11] Matveev,
*On algebraic numbers of small logarithmic height* (1996, Russian). [13] Matveev, Math. Notes 54
(1993) 1031–1034. [16] Bombieri–Vaaler, Invent. Math. 73 (1983). [19] Wüstholz, *A new approach to
Baker's theorem on linear forms in logarithms III* (1988) 399–410.
