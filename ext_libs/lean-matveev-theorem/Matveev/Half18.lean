module

public import Matveev.HalfField
public import Matveev.ZeroTestGen

/-!
# `Φ_s` at the half-integers ([M] (18.1))

Blueprint M6c5d4. Let `B` be a basis datum of `𝓜ₙ`, `L = K_n` its field (`HalfData.halfField`)
and `ι_L : K → L`. For `x = 2y + 1` and `s < S`, the value of `F_s` at `z = x/2` lies in `L`:
`Φ'_s(x/2, m̃) = Σ_u k_u δ_u ι_L(p_u)` (`phiHalf`), where
* `k_u = d₀Δ^{[m₀]}(2^{S−s−1}x, l₀, H)·Δ(Nχ̃(λ − w), m̃) ∈ ℤ` (`kHalf`);
* `δ_u = ι_L(ᾱ^{yλ_u}) h_{λ_u}`, `h_λ² = σ(ᾱ^λ)` (`deltaH`), so `δ_u = e^{(x/2)λ_u·ℓ}` in `ℂ`.
Then `Φ'_s(x/2, m̃) = strue s m̃ (x/2)` in `ℂ` (`coe_phiHalf`).
-/

@[expose] public section

open Real Finset

namespace Matveev

namespace AuxSetup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (A : AuxSetup K ι) (B : HalfData A.σ A.α A.ℓ)

/-- `ι_L : K → K_n`. -/
noncomputable abbrev ιL : K →+* B.halfField := rootFieldι A.σ B.ω

/-- The rational coefficient at `x/2`: `d₀Δ^{[m₀]}(2^{S−s−1}x, l₀, H)·Δ(Nχ̃(λ − w), m̃)`. -/
noncomputable def ratHalf (s : ℕ) (x : ℤ) (m : ι → ℕ) (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀})
    (h : A.inLs s u.2) : ℚ :=
  polyPart A.P.H A.hP.one_le_H A.P.L0 (A.P.S - s - 1) (m A.j₀) u.1 x *
    binomPart A.b A.j₀ (kInt (l := ((2 : ℝ) ^ s)⁻¹ • u.2.1)
      (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀) h A.hN) m

lemma ratHalf_isInt (s : ℕ) (x : ℤ) (m : ι → ℕ) (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀})
    (h : A.inLs s u.2) : ∃ k : ℤ, A.ratHalf s x m u h = k := by
  obtain ⟨k₁, hk₁⟩ := polyPart_isInt A.P.H A.hP.one_le_H A.P.L0 (A.P.S - s - 1) (m A.j₀) u.1
    (Nat.lt_succ_iff.mp u.1.2) x
  obtain ⟨k₂, hk₂⟩ := binomPart_isInt A.b A.j₀ (kInt (l := ((2 : ℝ) ^ s)⁻¹ • u.2.1)
    (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀) h A.hN) m
  exact ⟨k₁ * k₂, by rw [ratHalf, hk₁, hk₂]; push_cast; ring⟩

/-- The integer coefficient `k_u` (zero off `L_s`). -/
noncomputable def kHalf (s : ℕ) (x : ℤ) (m : ι → ℕ) (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) :
    ℤ := by
  classical
  exact if h : A.inLs s u.2 then (A.ratHalf_isInt s x m u h).choose else 0

lemma kHalf_eq (s : ℕ) (x : ℤ) (m : ι → ℕ) (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀})
    (h : A.inLs s u.2) : (A.kHalf s x m u : ℚ) = A.ratHalf s x m u h := by
  classical
  unfold kHalf
  simp only [h, ↓reduceDIte]
  exact (A.ratHalf_isInt s x m u h).choose_spec.symm

/-- The exponential part at `x/2 = y + ½`: `δ_u = ι_L(ᾱ^{yλ_u}) h_{λ_u}` (zero off `L_s`). -/
noncomputable def deltaH (s : ℕ) (y : ℤ) (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) :
    B.halfField := by
  classical
  exact if h : A.inLs s u.2 then
    A.ιL B (expPart A.σ A.α A.ℓ (AddSubgroup.zsmul_mem _ h y)) * (B.exists_half h).choose
  else 0

/-- **`Φ'_s(x/2, m̃) ∈ K_n`**, `x = 2y + 1`. -/
noncomputable def phiHalf (s : ℕ) (y : ℤ) (m : ι → ℕ) : B.halfField :=
  ∑ u, (A.kHalf s (2 * y + 1) m u : B.halfField) * A.deltaH B s y u * A.ιL B (A.p u)

/-- `δ_u = e^{(x/2)λ_u·ℓ}` in `ℂ`. -/
lemma coe_deltaH (s : ℕ) (y : ℤ) (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀})
    (h : A.inLs s u.2) :
    ((A.deltaH B s y u : B.halfField) : ℂ) =
      Complex.exp (((2 * y + 1 : ℤ) : ℂ) / 2 * A.dot (A.lam s u.2)) := by
  classical
  unfold deltaH
  simp only [h, ↓reduceDIte]
  rw [IntermediateField.coe_mul, rootFieldι_coe, (B.exists_half h).choose_spec.1,
    ← expPart_exp (AddSubgroup.zsmul_mem _ h y)]
  unfold halfRoot dot
  rw [← Complex.exp_add]
  congr 1
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply, zsmul_eq_mul]
  push_cast
  ring

/-- **The value at `x/2`**: `Φ'_s(x/2, m̃) = strue s m̃ (x/2)` in `ℂ`, for `s < S`. -/
theorem coe_phiHalf {s : ℕ} (hs : s < A.P.S) (y : ℤ) (m : ι → ℕ) :
    ((A.phiHalf B s y m : B.halfField) : ℂ) = A.strue s m (((2 * y + 1 : ℤ) : ℂ) / 2) := by
  classical
  unfold phiHalf strue
  rw [show ((∑ u, (A.kHalf s (2 * y + 1) m u : B.halfField) * A.deltaH B s y u *
      A.ιL B (A.p u) : B.halfField) : ℂ) = B.halfField.val (∑ u,
      (A.kHalf s (2 * y + 1) m u : B.halfField) * A.deltaH B s y u * A.ιL B (A.p u)) from rfl,
    map_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  unfold term
  by_cases h : A.inLs s u.2
  · simp only [h, ↓reduceDIte, map_mul, map_intCast]
    have hk : ((A.kHalf s (2 * y + 1) m u : ℤ) : ℂ) =
        (d0 A.P.H A.hP.one_le_H (m A.j₀) A.P.L0 : ℂ) *
          (Polynomial.hasseDeriv (m A.j₀) (genBinom ℂ A.P.H u.1)).eval
            ((2 : ℂ) ^ (A.P.S - s) * (((2 * y + 1 : ℤ) : ℂ) / 2)) *
          ((binomPart A.b A.j₀ (kInt (l := ((2 : ℝ) ^ s)⁻¹ • u.2.1)
            (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀) h A.hN) m : ℚ) : ℂ) := by
      have h1 := A.kHalf_eq s (2 * y + 1) m u h
      have h2 : ((A.kHalf s (2 * y + 1) m u : ℤ) : ℂ) =
          ((A.ratHalf s (2 * y + 1) m u h : ℚ) : ℂ) := by
        rw [← h1]; push_cast; rfl
      rw [h2, ratHalf, polyPart, Rat.cast_mul, Rat.cast_mul, Rat.cast_natCast,
        hasse_genBinom_cast]
      have e : (((2 ^ (A.P.S - s - 1) * (2 * y + 1) : ℤ) : ℚ) : ℂ) =
          (2 : ℂ) ^ (A.P.S - s) * (((2 * y + 1 : ℤ) : ℂ) / 2) := by
        have : A.P.S - s = (A.P.S - s - 1) + 1 := by omega
        rw [this, pow_succ]; push_cast; ring
      rw [e]
    have hd := A.coe_deltaH B s y u h
    have hv1 : B.halfField.val (A.deltaH B s y u) = ((A.deltaH B s y u : B.halfField) : ℂ) := rfl
    have hv2 : B.halfField.val (A.ιL B (A.p u)) = A.σ (A.p u) := rfl
    rw [hk, hv1, hd, hv2]
    ring
  · have h0 : A.deltaH B s y u = 0 := by unfold deltaH; simp [h]
    simp [h, h0]

end AuxSetup

end Matveev
