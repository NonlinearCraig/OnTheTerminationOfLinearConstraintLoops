module

public import Matveev.Eq177

/-!
# The point sets `𝒳_{s,ν}` as arithmetic progressions ([M] (11.4))

Blueprint M6c4f, item 1. With `X = |𝒳_{s,ν}|` and `δ = 2` for `ν = 0 < s`, `δ = 1` otherwise,
the points `apPt X δ k = (k − (X − 1)/2)δ` (`k < X`) are exactly those of `𝒳_{s,ν}`:
* `𝒳_{0,0} = {−X₀, …, X₀}` (`X = 2X₀ + 1`);
* `𝒳_{s,0} = {±1, ±3, …, ±(2X_s − 1)}` (`X = 2X_s`, `δ = 2`);
* `𝒳_{s,ν} = {−2^νX_s, …, 2^νX_s}` (`ν ≥ 1`, `X = 2^{ν+1}X_s + 1`).

`nodes_mem`: each node is an element of `𝒳_{s,ν}`. `abs_le_card`: `|z| ≤ |𝒳_{s,ν}|` for
`z ∈ 𝒳_{s,ν+1}` ([M]: `z₀ ≤ |𝒳_{s,ν}|`).
-/

@[expose] public section

open Real Finset

namespace Matveev

namespace MData

variable {P : MData}

/-- The difference of the progression `𝒳_{s,ν}`. -/
noncomputable def nodeδ (s ν : ℕ) : ℝ := if ν = 0 ∧ s ≠ 0 then 2 else 1

lemma one_le_nodeδ (s ν : ℕ) : 1 ≤ nodeδ s ν := by unfold nodeδ; split_ifs <;> norm_num

lemma nodeδ_le_two (s ν : ℕ) : nodeδ s ν ≤ 2 := by unfold nodeδ; split_ifs <;> norm_num

lemma card_Xset_nat (s ν : ℕ) :
    (P.Xset s ν).card =
      if ν = 0 then (if s = 0 then 2 * P.X 0 + 1 else 2 * P.X s) else 2 ^ (ν + 1) * P.X s + 1 := by
  have h := card_Xset (P := P) s ν
  split_ifs at h ⊢ <;> exact_mod_cast h

/-- **The nodes are the points of `𝒳_{s,ν}`**. -/
theorem nodes_mem (s ν : ℕ) {k : ℕ} (hk : k < (P.Xset s ν).card) :
    ∃ x : ℤ, (x : ℝ) = apPt (P.Xset s ν).card (nodeδ s ν) k ∧ x ∈ P.Xset s ν := by
  have hc := card_Xset_nat (P := P) s ν
  unfold apPt nodeδ
  by_cases hν : ν = 0
  · subst hν
    by_cases hs : s = 0
    · subst hs
      simp only [↓reduceIte] at hc
      simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, mul_one]
      refine ⟨(k : ℤ) - P.X 0, ?_, ?_⟩
      · rw [hc]; push_cast; ring
      · simp only [Xset, ↓reduceIte, mem_Icc]
        rw [hc] at hk
        omega
    · simp only [hs, ↓reduceIte] at hc
      simp only [ne_eq, hs, not_false_eq_true, and_self, ↓reduceIte]
      refine ⟨2 * ((k : ℤ) - P.X s) + 1, ?_, ?_⟩
      · rw [hc]; push_cast; ring
      · simp only [Xset, hs, ↓reduceIte, mem_image, mem_Icc]
        rw [hc] at hk
        exact ⟨(k : ℤ) - P.X s, by omega, rfl⟩
  · simp only [hν, ↓reduceIte] at hc
    simp only [hν, false_and, ↓reduceIte, mul_one]
    set t := 2 ^ ν * P.X s with ht
    have h2 : 2 ^ (ν + 1) * P.X s = 2 * t := by rw [ht, pow_succ]; ring
    rw [h2] at hc
    refine ⟨(k : ℤ) - t, ?_, ?_⟩
    · rw [hc]; push_cast; ring
    · simp only [Xset, hν, ↓reduceIte, mem_Icc]
      rw [hc] at hk
      have : ((2 : ℤ) ^ ν * (P.X s : ℤ)) = (t : ℤ) := by rw [ht]; push_cast; ring
      rw [this]
      omega

/-- `|z| ≤ |𝒳_{s,ν}|` for `z ∈ 𝒳_{s,ν+1}`. -/
theorem abs_le_card (s ν : ℕ) {z : ℤ} (hz : z ∈ P.Xset s (ν + 1)) :
    |(z : ℝ)| ≤ (P.Xset s ν).card := by
  have hc := card_Xset_nat (P := P) s ν
  simp only [Xset, Nat.add_one_ne_zero, ↓reduceIte, mem_Icc] at hz
  have hz' : |z| ≤ 2 ^ (ν + 1) * (P.X s : ℤ) := abs_le.mpr ⟨by linarith, hz.2⟩
  have hzr : |(z : ℝ)| ≤ 2 ^ (ν + 1) * (P.X s : ℝ) := by exact_mod_cast hz'
  refine hzr.trans ?_
  by_cases hν : ν = 0
  · subst hν
    by_cases hs : s = 0
    · subst hs
      simp only [↓reduceIte] at hc
      rw [hc]; push_cast; linarith
    · simp only [hs, ↓reduceIte] at hc
      rw [hc]; push_cast; linarith
  · simp only [hν, ↓reduceIte] at hc
    rw [hc]; push_cast; linarith

lemma X_pos (hP : P.Valid) (s : ℕ) : 0 < P.X s := by
  have h := X_mul_ge (P := P) s
  have hG := hP.G_pos
  have hD : (0 : ℝ) < P.D := by linarith [hP.hD]
  by_contra h0
  push Not at h0
  have : P.X s = 0 := by omega
  rw [this] at h
  simp at h
  nlinarith

lemma one_le_card_Xset (hP : P.Valid) (s ν : ℕ) : 1 ≤ (P.Xset s ν).card := by
  have hc := card_Xset_nat (P := P) s ν
  have hX := X_pos hP s
  have hX0 := X_pos hP 0
  split_ifs at hc <;> rw [hc] <;> omega

end MData

end Matveev
