# The cited zero estimate (Wüstholz, via Matveev's Proposition 19.1)

> **Archived (2026-11-28).** A historical planning note, kept for the record. It is superseded by `docs/blueprint/m6c.md` and `docs/blueprint/pdf-transcriptions.md`; see `docs/README.md`.

Status: **to be cited** (see the roadmap decision). We transcribe it from Matveev, Izv. Math.
64:6 (2000), §19, pp. 1256–1257 (Proposition 19.1 = Wüstholz, *A new approach to Baker's
theorem on linear forms in logarithms III*, Theorem 1.1). Matveev states it in an adapted form
"for the case of homogeneous linear forms", taking into account corrections from
Baker–Wüstholz, Yu Kunrui and Waldschmidt.

> ✅ **Superseded (2026-11-26):** the statement has been read from the page images; see §19 of
> `pdf-transcriptions.md`, which resolves every **[verify]** mark below.
>
> (Old note) ⚠️ **Incomplete transcription.** The text extracted from the PDF mangles Greek letters and
> displayed formulas. The parts marked **[verify]** must be read off the PDF page (p. 1257)
> before any Lean statement is written. Since we cite this result rather than prove it, a
> transcription error would make the whole development unsound.

## Setting

* Algebraic subgroups of `𝔾ₐ × 𝔾ₘⁿ` have the form `H = Hₐ × Hₘ` with `Hₐ ∈ {0, 𝔾ₐ}`.
  A connected `Hₘ` of codimension `ϰ` **[verify symbol]** is defined by `Y^l = 1` for
  `l ∈ M`, where `M = ⟨v₁, …, v_ϰ⟩_ℤ ⊂ ℤⁿ` is a lattice. `r = rank H`.
* `d(j₁, …, j_ϰ) = |det(v_{i, j_k})|`, which does not depend on the basis of `M`.
* Hilbert-polynomial coefficients `Θ(H; i₁, …, i_r)` **[verify symbol]**, bounded by `d(·)` as
  in the two displayed inequalities **[verify]**.
* Data: `b = (b₁, …, bₙ)` with `bₙ ≠ 0`; `α = (α₁, …, αₙ)` nonzero algebraic numbers.
  Differential operators `∂ⱼ` on `ℂ[Y₀, …, Yₙ]` as in Matveev (3.1) **[verify definition]**.
* Integers: degrees `L₀, …, Lₙ ≥ 0`; zeros `X₀ ≥ ⋯ ≥ Xₙ ≥ 0` with `Σ Xᵢ ≤ X`;
  multiplicities `M₀ ≥ ⋯ ≥ Mₙ ≥ 0` with `Σ Mᵢ ≤ M`.
* Condition (19.1), for all `0 ≤ ϰ ≤ n` and all `m ∈ {0,1}^{n+1}` with `‖m‖ = ϰ + 1`:
  `(X + 1)·C(M + ϰ + 1 − δ_{ϰ,n}, ϰ + 1 − δ_{ϰ,n}) > (ϰ + 1)! L₀^{m₀} ⋯ Lₙ^{mₙ}`
  **[verify: binomial coefficient shape]**.
* Cases: (i) if `Lie H ⊂ (b₀, …, bₙ₋₁)^⊥` **[verify]**, set `ϰ = r − 1`, otherwise `ϰ = r`;
  (ii) if some `x ∈ {1, …, X}` has `(x, α₁^x, …, αₙ^x) ∈ H(ℚ̄)`, set `E = 1`, otherwise
  `E = X_{r−1} + 1` **[verify]**.

## Statement (Proposition 19.1)

If there is a polynomial `P ∈ ℂ[Y₀, …, Yₙ]`, `P ≠ 0`, with `deg_{Yⱼ} P ≤ Lⱼ`, such that

  (19.2) `∂₀^{μ₀} ⋯ ∂ₙ₋₁^{μₙ₋₁} P (x, α₁^x, …, αₙ^x) = 0`

for `x = 0, …, X` and all `μ ∈ ℕ₀ⁿ` with `‖μ‖ ≤ M`, then there is a connected algebraic
subgroup `H ⊊ 𝔾ₐ × 𝔾ₘⁿ` of rank `r < n + 1` such that for all `0 ≤ i₁ < ⋯ < i_r ≤ n`

  (19.3) `Θ(H; i₁, …, i_r) ≤ κ_r L_{i₁} ⋯ L_{i_r}`, with `κ_r = r! E⁻¹ (M^{r−1} + …)⁻¹`
  **[verify: the whole of (19.3)]**.

## For the Lean statement (later, milestone M6)

* Needs a Lean notion of connected algebraic subgroups of `𝔾ₐ × 𝔾ₘⁿ` and their Hilbert
  polynomials. For this split torus case it can probably be made concrete: a subgroup is
  determined by `Hₐ ∈ {0, 𝔾ₐ}` and a saturated sublattice `M ⊂ ℤⁿ`, and the needed
  coefficients `Θ` reduce to minors `d(·)` of a basis of `M` by the displayed inequalities.
  If so, the cited statement can be phrased with lattices and determinants only, avoiding
  algebraic geometry in Lean. **This should be confirmed against Wüstholz or Baker–Wüstholz
  2007.**
* Matveev uses the result only through Proposition 19.2 (same section), whose conclusion is
  arithmetic: independent vectors `Zᵢ ∈ ℤⁿ` with `b ∈ ⟨Z₁, …, Z_ϰ⟩_ℚ` and bounds on
  `Aᵢ = Σⱼ Aⱼ |Z_{i,j}|`. An alternative is to **cite Proposition 19.2 instead**: it is stated
  purely in terms of integer vectors and real inequalities, so it is much easier to transcribe
  faithfully into Lean, at the cost of citing more of Matveev's own argument.
