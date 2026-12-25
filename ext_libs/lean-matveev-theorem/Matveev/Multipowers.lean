module

public import Matveev.Cited.Blichfeldt
public import Matveev.Cited.Matveev1Lemma51
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# The sets of multipowers `L_s` ([M] §10)

Blueprint M6c2b. Let `Λ ⊇ ℤⁿ` be a lattice of index `N` (for [M], `Λ = fracMult σ α ℓ` =
`𝓜ₙ`).

* **`L₀`** (`exists_L0`, [M] (10.4)): a finite set of points of `𝒲₀ ∩ (Λ + v₀)` containing `v₀`,
  with `X ≤ |L₀| ≤ X + 1` for `X = (½nη)^{−κ}(N/Ω)Lⁿ`. It comes from Blichfeldt
  (`blichfeldt_count`) and the volume bound `matveev1_lemma51`. [M] takes `|L₀| = [X] + 1`; we
  take `⌈X⌉`, which satisfies the same two bounds.
* **`L_s`** (`Ls`, (10.5)): `L_s = 2^{−s}L₀ ∩ (Λ + v_s)`, `v_s = 2^{−s}v₀`. Then `v_s ∈ L_s` and
  `2L_{s+1} ⊆ L_s` ((9.2), `two_smul_mem_Ls`).
-/

@[expose] public section

open MeasureTheory Finset

namespace Matveev

variable {ι : Type*} [Fintype ι]

lemma solidW0_measurable (ℓ : ι → ℂ) (A : ι → ℝ) (L η : ℝ) : MeasurableSet (solidW0 ℓ A L η) := by
  have h1 : MeasurableSet {w : ι → ℝ | ∀ j, |w j| ≤ L / (2 * A j)} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ measurableSet_le (by fun_prop) measurable_const
  have h2 : MeasurableSet {w : ι → ℝ | ‖∑ j, (w j : ℂ) * ℓ j‖ ≤ L / η} :=
    measurableSet_le (by fun_prop) measurable_const
  exact h1.inter h2

lemma solidW0_bounded (ℓ : ι → ℂ) (A : ι → ℝ) (L η : ℝ) :
    Bornology.IsBounded (solidW0 ℓ A L η) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨∑ j, |L / (2 * A j)|, fun w hw ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  rw [Real.norm_eq_abs]
  exact (hw.1 j).trans ((le_abs_self _).trans
    (single_le_sum (f := fun j ↦ |L / (2 * A j)|) (fun _ _ ↦ abs_nonneg _) (mem_univ j)))

/-- **[M] (10.4)**: a set `L₀ ∋ v₀` of `⌈X⌉` points of `𝒲₀ ∩ (Λ + v₀)`,
`X = (½nη)^{−κ}(N/Ω)Lⁿ`. -/
theorem exists_L0 (Λ : AddSubgroup (ι → ℝ)) (hΛ : intLattice ι ≤ Λ)
    (hN : (intLattice ι).relIndex Λ ≠ 0) (ℓ : ι → ℂ) (A : ι → ℝ) (hA : ∀ j, 0 < A j)
    (hℓA : ∀ j, ‖ℓ j‖ ≤ A j) (χ : ℕ) (hχ : χ = 1 ∨ χ = 2) (hreal : χ = 1 → ∀ j, (ℓ j).im = 0)
    {L η : ℝ} (hL : 0 < L) (hη : 2 / (Fintype.card ι : ℝ) ≤ η) (hn : 1 ≤ Fintype.card ι) :
    ∃ (L₀ : Finset (ι → ℝ)) (v₀ : ι → ℝ), v₀ ∈ L₀ ∧
      (∀ l ∈ L₀, l ∈ solidW0 ℓ A L η ∧ l - v₀ ∈ Λ) ∧
      ((Fintype.card ι : ℝ) / 2 * η)⁻¹ ^ χ *
          ((intLattice ι).relIndex Λ * L ^ Fintype.card ι / ∏ j, A j) ≤ L₀.card ∧
      (L₀.card : ℝ) ≤ ((Fintype.card ι : ℝ) / 2 * η)⁻¹ ^ χ *
          ((intLattice ι).relIndex Λ * L ^ Fintype.card ι / ∏ j, A j) + 1 := by
  classical
  set N := (intLattice ι).relIndex Λ with hNdef
  set V := ((Fintype.card ι : ℝ) / 2 * η)⁻¹ ^ χ * (L ^ Fintype.card ι / ∏ j, A j) with hV
  set X := ((Fintype.card ι : ℝ) / 2 * η)⁻¹ ^ χ * (N * L ^ Fintype.card ι / ∏ j, A j) with hX
  have hXV : X = N * V := by rw [hX, hV]; ring
  have hΩ : 0 < ∏ j, A j := prod_pos fun j _ ↦ hA j
  have hn0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  have hηpos : 0 < η := lt_of_lt_of_le (by positivity) hη
  have hη0 : 0 < ((Fintype.card ι : ℝ) / 2 * η)⁻¹ := by positivity
  have hV0 : 0 ≤ V := by positivity
  obtain ⟨v₀, P, hPS, hPΛ, hcard⟩ := blichfeldt_count Λ hΛ hN (solidW0 ℓ A L η)
    (solidW0_measurable ℓ A L η) (solidW0_bounded ℓ A L η)
  have hvol := matveev1_lemma51 ℓ A hA hℓA χ hχ hreal hL hη
  -- `X ≤ |P|`
  have hXP : X ≤ P.card := by
    have h1 : (N : ENNReal) * ENNReal.ofReal V ≤ P.card :=
      (by gcongr : (N : ENNReal) * ENNReal.ofReal V ≤ N * volume (solidW0 ℓ A L η)).trans hcard
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_natCast P.card, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    rw [hXV]; exact h1
  -- choose `⌈X⌉` of these points
  have hX0 : 0 < X := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
    rw [hXV]; positivity
  obtain ⟨L₀, hL₀P, hL₀card⟩ := exists_subset_card_eq (s := P) (n := ⌈X⌉₊)
    (Nat.ceil_le.mpr hXP)
  have hne : L₀.Nonempty := by
    rw [← card_pos, hL₀card]; exact Nat.ceil_pos.mpr hX0
  obtain ⟨v₁, hv₁⟩ := hne
  refine ⟨L₀, v₁, hv₁, fun l hl ↦ ⟨hPS (hL₀P hl), ?_⟩, ?_, ?_⟩
  · have h1 := hPΛ l (hL₀P hl)
    have h2 := hPΛ v₁ (hL₀P hv₁)
    have : l - v₁ = (l - v₀) - (v₁ - v₀) := by abel
    rw [this]; exact Λ.sub_mem h1 h2
  · rw [hL₀card]; exact Nat.le_ceil X
  · rw [hL₀card]; exact (Nat.ceil_lt_add_one hX0.le).le

/-- **[M] (10.5)**: `L_s = 2^{−s}L₀ ∩ (Λ + v_s)`, `v_s = 2^{−s}v₀`. -/
noncomputable def Ls (Λ : AddSubgroup (ι → ℝ)) (L₀ : Finset (ι → ℝ)) (v₀ : ι → ℝ) (s : ℕ) :
    Finset (ι → ℝ) := by
  classical
  exact (L₀.image fun l ↦ ((2 : ℝ) ^ s)⁻¹ • l).filter fun l ↦ l - ((2 : ℝ) ^ s)⁻¹ • v₀ ∈ Λ

lemma mem_Ls {Λ : AddSubgroup (ι → ℝ)} {L₀ : Finset (ι → ℝ)} {v₀ : ι → ℝ} {s : ℕ}
    {l : ι → ℝ} :
    l ∈ Ls Λ L₀ v₀ s ↔ (∃ l₀ ∈ L₀, ((2 : ℝ) ^ s)⁻¹ • l₀ = l) ∧ l - ((2 : ℝ) ^ s)⁻¹ • v₀ ∈ Λ := by
  classical
  simp [Ls]

/-- `v_s ∈ L_s`. -/
lemma vs_mem_Ls {Λ : AddSubgroup (ι → ℝ)} {L₀ : Finset (ι → ℝ)} {v₀ : ι → ℝ} (hv₀ : v₀ ∈ L₀)
    (s : ℕ) : ((2 : ℝ) ^ s)⁻¹ • v₀ ∈ Ls Λ L₀ v₀ s :=
  mem_Ls.mpr ⟨⟨v₀, hv₀, rfl⟩, by simp⟩

/-- **[M] (9.2)**: `2L_{s+1} ⊆ L_s`. -/
lemma two_smul_mem_Ls {Λ : AddSubgroup (ι → ℝ)} {L₀ : Finset (ι → ℝ)} {v₀ : ι → ℝ} {s : ℕ}
    {l : ι → ℝ} (hl : l ∈ Ls Λ L₀ v₀ (s + 1)) : (2 : ℝ) • l ∈ Ls Λ L₀ v₀ s := by
  obtain ⟨⟨l₀, hl₀, rfl⟩, hΛ⟩ := mem_Ls.mp hl
  refine mem_Ls.mpr ⟨⟨l₀, hl₀, ?_⟩, ?_⟩
  · rw [smul_smul, pow_succ]; congr 1; field_simp
  · have h2 : (2 : ℝ) • (((2 : ℝ) ^ (s + 1))⁻¹ • l₀) - ((2 : ℝ) ^ s)⁻¹ • v₀ =
        (2 : ℤ) • (((2 : ℝ) ^ (s + 1))⁻¹ • l₀ - ((2 : ℝ) ^ (s + 1))⁻¹ • v₀) := by
      ext j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, pow_succ]
      push_cast
      field_simp
    rw [h2]
    exact Λ.zsmul_mem hΛ 2

end Matveev
