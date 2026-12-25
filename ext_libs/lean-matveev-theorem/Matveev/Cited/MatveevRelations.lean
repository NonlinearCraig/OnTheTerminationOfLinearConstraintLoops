module

public import Matveev.SmallRelations

/-!
# Small integer relations among logarithms ([M] (21.5))

✅ **Formerly cited, now proved** (`Matveev/SmallRelations.lean`, 2026-12-01, not by [M]'s proof: see
`docs/blueprint/remaining.md`). E. M. Matveev, Izv. Math. 64:6 (2000), 1217–1269 ([M]), §21, (21.5)
(p. 1264), which combines

* Lemma 4.3 (= [8]: Matveev 1993, Theorem 2), inequality (4.1): a lattice
  `M = ⟨v₁, …, vₙ⟩_ℤ` of rank `r < n` with `0 < ‖v_j‖ ≤ A_j` has `n − r` independent integer
  relations `Σ_j m_{i,j} v_j = 0` with
  `∏_i max_j{|m_{i,j}| A_j} ≤ (n choose r)^{1/2} B(‖·‖, r)/Vol_r M · A₁ ⋯ Aₙ`;
* Lemma 5.3, (5.7) (proved in [M] §22, via (5.5) and Prop. 5.2 = [11]: Matveev 1996, Cor. 4):
  `B(‖·‖, r)/Vol_r M ≤ 2.2 (r/2)! (3/π)^{r/2} ((9/8) D^{3/2} ln(eD))^r`;
* the numerical bound `… ≤ 4 √n (n R)^{r/2} A₁ ⋯ Aₙ`, `R = D³ ln²(eD)` (`Crel`).

Transcription notes.
* [M] applies Lemma 4.3 in the space `E_κ(K)` of §5 to the images `v_j` of `α_j` (with the fixed
  logarithms `ln α_j`), with the norm `H_κ(v_j) = max{D h(α_j), |ln α_j|} ≤ A_j`. A relation
  `Σ m_j v_j = 0` holds iff `Σ m_j ln α_j = 0` (then `∏ α_j^{m_j} = 1`, so the other coordinates
  vanish too), and the rank of `M` is the dimension `r` of the `ℚ`-span of the `ln α_j`.
* [M] states (21.5) for `1 < r < n`. We also use it for `r = 1` (for the rank `r − 1` of the
  logarithms other than an essential one). There the first inequality of (21.5) gives
  `2.2 · √3 · √n · (9/8) D^{3/2} ln(eD) · Γ(3/2)/√π · Ω ≈ 2.14 √n √R Ω ≤ 4 √n (n R)^{1/2} Ω`.
* ✅ `K = ℚ` (the derivation below was checked, given (5.6): `docs/blueprint/release-review.md` §5;
  (4.1), (5.3), (5.6) and Lemma 5.3 themselves are taken from [M]). (5.7) is stated for `K ≠ ℚ`. For `K = ℚ`, [M] uses (5.6),
  `Vol_r M ≥ P₁ ⋯ P_r` (logarithms of primes, with `π` inserted). (21.5) is written without
  distinguishing the two cases, and for `D = 1` (`R = 1`) the bound `4 √n n^{r/2}` follows from
  (5.6) by the same estimate.
-/

@[expose] public section

open NumberField Height Real

namespace Matveev

/-- ✅ **Small relations** ([M] (21.5); see the module docstring). If the logarithms span a
`ℚ`-space of dimension `r < n`, there are `n − r` independent integer relations whose weighted
sizes `X_i ≥ max_j |m_{i,j}| A_j` have product at most `4 √n (n R)^{r/2} A₁ ⋯ Aₙ`. -/
theorem matveev_small_relations {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {ι : Type*} [Fintype ι] (α : ι → K) (ℓ : ι → ℂ)
    (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hℓ0 : ∀ j, ℓ j ≠ 0)
    (A : ι → ℝ) (hA : ∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j)
    (r : ℕ) (hr : Module.finrank ℚ (Submodule.span ℚ (Set.range ℓ)) = r)
    (hrn : r < Fintype.card ι) :
    ∃ (m : Fin (Fintype.card ι - r) → ι → ℤ) (X : Fin (Fintype.card ι - r) → ℝ),
      LinearIndependent ℤ m ∧ (∀ i, ∑ j, (m i j : ℂ) * ℓ j = 0) ∧
      (∀ i, 0 ≤ X i) ∧ (∀ i j, (|m i j| : ℝ) * A j ≤ X i) ∧
      ∏ i, X i ≤ Crel (Fintype.card ι) r (Module.finrank ℚ K) * ∏ j, A j :=
  SmallRelations.small_relations σ α ℓ hℓ hℓ0 A hA r hr hrn

end Matveev
