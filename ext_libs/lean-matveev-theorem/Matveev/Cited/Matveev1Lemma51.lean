module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Matveev.SectionVolume

/-!
# The volume of the truncated box `𝒲₀` ([M] §10, from [1] Lemma 5.1)

✅ **Formerly cited, now proved** (`Matveev/SectionVolume.lean`, 2026-11-30). E. M. Matveev, Izv.
Math. 64:6 (2000) ([M]), §10 (p. 1239), quoting [1] (Matveev, Izv. Math. 62 (1998), part I), Lemma 5.1. Take weights `A_j ≥ |ln α_j|`, `L > 0`,
and `η ≥ η₀ = 2/n`. Let `𝒲` be the box `|w_j| ≤ L/(2A_j)` (10.2), and
`𝒲₀ = 𝒲 ∩ {|w · ln α| ≤ L/η}` (10.3). Then

`Vol 𝒲₀ ≥ (η/η₀)^{−κ} Vol 𝒲 = (½nη)^{−κ} Lⁿ/Ω`.

The proof here is elementary (`Matveev/SectionVolume.lean`): `𝒲` is a box, so integrating out one
coordinate at a time replaces the Brunn–Minkowski theorem. The proof in [1], as described in [M],
uses that theorem ([M] Prop. 22.1, Lemma 22.2: the volumes of
the sections of `𝒲` by translates of a subspace are `1/d`-concave). The exponent is
`ρ = rank_ℂ{ln α_j} ≤ κ`, the real dimension of the span of the `ln α_j` in `ℂ`.

Transcription notes.
* For `κ = 1`, [M] assumes the logarithms real (§3), so `ρ = 1`. We state this as the hypothesis
  `hreal`. For `κ = 2`, `ρ ≤ 2` always holds.
* `𝒲₀` is `solidW0` below. `sup{|w · ln α| : w ∈ 𝒲} ≤ L/η₀` holds by `|ln α_j| ≤ A_j`.
* ✅ Statement checked against the page images of [M] p. 1239 (2026-11-26) and [1] p. 738 (2026-11-30).
-/

@[expose] public section

open MeasureTheory

namespace Matveev

/-- [M] (10.2)–(10.3): `𝒲₀ = {w : |w_j| ≤ L/(2A_j), |Σ w_j ℓ_j| ≤ L/η}`. -/
def solidW0 {ι : Type*} [Fintype ι] (ℓ : ι → ℂ) (A : ι → ℝ) (L η : ℝ) : Set (ι → ℝ) :=
  {w | (∀ j, |w j| ≤ L / (2 * A j)) ∧ ‖∑ j, (w j : ℂ) * ℓ j‖ ≤ L / η}

/-- ✅ **[1] Lemma 5.1** (see the module docstring):
`Vol 𝒲₀ ≥ (½nη)^{−κ} Lⁿ/Ω`. -/
theorem matveev1_lemma51 {ι : Type*} [Fintype ι] (ℓ : ι → ℂ) (A : ι → ℝ)
    (hA : ∀ j, 0 < A j) (hℓA : ∀ j, ‖ℓ j‖ ≤ A j) (χ : ℕ) (hχ : χ = 1 ∨ χ = 2)
    (hreal : χ = 1 → ∀ j, (ℓ j).im = 0) {L η : ℝ} (hL : 0 < L)
    (hη : 2 / (Fintype.card ι : ℝ) ≤ η) :
    ENNReal.ofReal (((Fintype.card ι : ℝ) / 2 * η)⁻¹ ^ χ * (L ^ Fintype.card ι / ∏ j, A j)) ≤
      volume (solidW0 ℓ A L η) := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hn
  · have hχ0 : χ ≠ 0 := by omega
    simp [h0, hχ0]
  set n := Fintype.card ι
  set e : ι ≃ Fin n := Fintype.equivFin ι
  have hpres := volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℝ) e
  have hprod : ∏ j, A (e.symm j) = ∏ j, A j := e.symm.prod_comp A
  -- the bound for `𝒲₀` in the coordinates `Fin n`
  have key : ENNReal.ofReal (((n : ℝ) / 2 * η)⁻¹ ^ χ * (L ^ n / ∏ j, A j)) ≤
      volume {w : Fin n → ℝ | (∀ j, |w j| ≤ L / (2 * A (e.symm j))) ∧
        ‖∑ j, (w j : ℂ) * ℓ (e.symm j)‖ ≤ L / η} := by
    rcases hχ with rfl | rfl
    · have h := SectionVolume.volume_small_box hn (fun j ↦ (ℓ (e.symm j)).re)
        (fun j ↦ A (e.symm j)) (fun j ↦ hA _)
        (fun j ↦ (Complex.abs_re_le_norm _).trans (hℓA _)) hL hη
      rw [Module.finrank_self, hprod] at h
      refine h.trans_eq ?_
      congr 1
      ext w
      have hsum : ∑ j, (w j : ℂ) * ℓ (e.symm j) =
          ((∑ j, w j • (ℓ (e.symm j)).re : ℝ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_eq_mul, Complex.ofReal_mul]
        congr 1
        exact Complex.ext rfl (by simpa using hreal rfl _)
      simp only [Set.mem_ofPred_eq, hsum, Complex.norm_real]
    · have h := SectionVolume.volume_small_box hn (fun j ↦ ℓ (e.symm j))
        (fun j ↦ A (e.symm j)) (fun j ↦ hA _) (fun j ↦ hℓA _) hL hη
      rw [Complex.finrank_real_complex, hprod] at h
      simpa only [Complex.real_smul] using h
  refine key.trans_eq ?_
  rw [← hpres.measure_preimage_equiv]
  congr 1
  ext w
  have hw : ∀ j, MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) e w j = w (e.symm j) := by
    intro j
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply, Equiv.symm_apply_apply]
  simp only [solidW0, Set.mem_preimage, Set.mem_ofPred_eq, hw]
  rw [e.symm.forall_congr_left, e.symm.sum_comp (fun i ↦ (w i : ℂ) * ℓ i)]
  simp

end Matveev
