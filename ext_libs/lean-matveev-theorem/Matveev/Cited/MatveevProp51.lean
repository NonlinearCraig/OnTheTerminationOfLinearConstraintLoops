module

public import Matveev.IndexBound

/-!
# A lower bound for products of heights of independent logarithms ([M] (5.1))

✅ **Formerly cited, now proved** (`Matveev/FracLattice.lean` and `Matveev/IndexBound.lean`, 2026-12-01, by
the method of [5] with other parameters). E. M. Matveev, Izv. Math. 64:6 (2000) ([M]), §5, inequality (5.1)
(p. 1228). It is [M]'s form of Proposition 5.1 (= [5]: Matveev 1999, Theorem 6.2, a lower
bound for products of extended heights of independent vectors in the logarithmic space
`M_κ(K)`). For `n` logarithms `ln α₁, …, ln αₙ` that are linearly independent over `ℤ`, with
`A_j ≥ max{D h(α_j), |ln α_j|}`:

`A₁ ⋯ Aₙ ξ₀(n) (D/N) ln(e^{4+n} D) > 1`        (5.1)

Here `N = [Mₙ : M'ₙ]` is the index of the integer multipowers in the lattice of fractional
multipowers (§10: `(intLattice ι).relIndex (fracMult σ α ℓ)`). Also `ξ₀(0) = 1`, `ξ₀(1) = 1.5`,
and `ξ₀(ν) = 3.1^ν ν^κ/κ` for `ν ≥ 2` (`xi0`).

`matveev_prop51_index` includes that `N` is finite. In [M] this is implicit: `Mₙ`
is a lattice of the same rank as `M'ₙ`. **(5.2)**, `A₁ ⋯ Aₙ ξ₀(n) D ln(e^{4+n} D) > 1`, follows
since `N ≥ 1` (`matveev_prop51`); [M] obtains it the same way.

Transcription notes.
* `K ⊂ ℂ` is modelled by `σ : K →+* ℂ`, `κ = chi σ`, and `D h = logHeight₁`.
* The lattice `Mₙ` is modelled by `fracMult` (see `Matveev/FracMult.lean`).
* ✅ Verified against the page image, p. 1228 (2026-11-26): (5.1) and (5.2) for `ℤ`-independent
  logarithms.
-/

@[expose] public section

open NumberField Height Real

namespace Matveev

/-- ✅ **[M] (5.1)** (see the module docstring): the index
`N = [𝓜ₙ : ℤⁿ]` is finite and `A₁ ⋯ Aₙ ξ₀(n) (D/N) ln(e^{4+n} D) > 1`. -/
theorem matveev_prop51_index {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {ι : Type*} [Fintype ι] (α : ι → K) (ℓ : ι → ℂ)
    (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hind : LinearIndependent ℤ ℓ)
    (A : ι → ℝ) (hA : ∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j) :
    (intLattice ι).relIndex (fracMult σ α ℓ) ≠ 0 ∧
      1 < (∏ j, A j) * xi0 (Fintype.card ι) (chi σ) *
        ((Module.finrank ℚ K : ℝ) / (intLattice ι).relIndex (fracMult σ α ℓ)) *
        log (exp (4 + Fintype.card ι) * (Module.finrank ℚ K : ℝ)) :=
  IndexBound.index σ α ℓ hℓ hind A hA

lemma xi0_nonneg (ν χ : ℕ) : 0 ≤ xi0 ν χ := by
  unfold xi0; split_ifs <;> positivity

/-- **[M] (5.2)** (from (5.1), since `N ≥ 1`): `A₁ ⋯ Aₙ ξ₀(n) D ln(e^{4+n} D) > 1`. -/
theorem matveev_prop51 {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {ι : Type*} [Fintype ι] (α : ι → K) (ℓ : ι → ℂ)
    (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hind : LinearIndependent ℤ ℓ)
    (A : ι → ℝ) (hA : ∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j) :
    1 < (∏ j, A j) * xi0 (Fintype.card ι) (chi σ) * (Module.finrank ℚ K : ℝ) *
      log (exp (4 + Fintype.card ι) * (Module.finrank ℚ K : ℝ)) := by
  obtain ⟨hN, h⟩ := matveev_prop51_index σ α ℓ hℓ hind A hA
  set N := (intLattice ι).relIndex (fracMult σ α ℓ)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
  have hD : (1 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hA0 : 0 ≤ ∏ j, A j := Finset.prod_nonneg fun j _ ↦ (norm_nonneg _).trans (hA j).2
  have hlog : 0 ≤ log (exp (4 + Fintype.card ι) * (Module.finrank ℚ K : ℝ)) := by
    rw [log_mul (exp_pos _).ne' (by linarith), log_exp]
    have := log_nonneg hD
    positivity
  have hDN : (Module.finrank ℚ K : ℝ) / N ≤ Module.finrank ℚ K :=
    div_le_self (by linarith) hN1
  have h0 : 0 ≤ (∏ j, A j) * xi0 (Fintype.card ι) (chi σ) :=
    mul_nonneg hA0 (xi0_nonneg _ _)
  calc 1 < _ := h
    _ ≤ (∏ j, A j) * xi0 (Fintype.card ι) (chi σ) * (Module.finrank ℚ K : ℝ) *
          log (exp (4 + Fintype.card ι) * (Module.finrank ℚ K : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDN h0) hlog

end Matveev
