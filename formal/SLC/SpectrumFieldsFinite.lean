import SLC.Sharp

/-!
# Theorem 37, finite field pairs

The two parameters are ratios of small integers. We use the same
deterministic update and the same ranking coefficients over ℚ and ℝ.
-/

namespace SLC.SpectrumFields

def FinitePair (a b : ℚ) (d t : ℕ) : Prop :=
  1 ≤ a ∧ 0 ≤ b ∧ Sharp.Exact a b d t ∧ Sharp.Exact (a : ℝ) (b : ℝ) d t ∧
  Sharp.SharedRank a b d

/-- d and t here are predecessors of the desired depth and time.
Clearing the two denominators row by row needs coefficients at most
2(t+1). The common odd integer 2(t-d)+1 is positive even at equality. -/
theorem parameters {d t : ℕ} (ht : d ≤ t) :
    ∃ a b : ℚ, 1 ≤ a ∧ 0 ≤ b ∧ (a-1)*b = d ∧ a*b = t + (1:ℚ)/2 ∧
    ∃ p q : ℕ, 1 ≤ q ∧ q ≤ p ∧ p ≤ 2*(t+1) ∧ q*a = p ∧ 2*b = q := by
  let b : ℚ := t - (d : ℚ) + 1/2
  let a : ℚ := 1 + (d : ℚ)/b
  have le : (d : ℚ) ≤ t := Nat.cast_le.mpr ht
  have hb : 0 < b := by unfold b; linarith
  have ha : 1 ≤ a := le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hb.le)
  have g : (a-1)*b = d := by
    rw [show a-1 = (d : ℚ)/b by unfold a; ring,div_mul_cancel₀ _ hb.ne']
  have eb : b = t - (d : ℚ) + 1/2 := rfl
  have eq : 2*b = ((2*(t-d)+1 : ℕ) : ℚ) := by
    push_cast [Nat.cast_sub ht]
    linarith only [eb]
  have h : a*b = t + (1:ℚ)/2 := by linarith only [g,eb]
  refine ⟨a,b,ha,hb.le,g,h,2*t+1,2*(t-d)+1,by omega,by omega,by omega,?_,eq⟩
  rw [← eq]
  push_cast
  linarith only [h]

theorem finite_pair {d t : ℕ} (hd : 1 ≤ d) (ht : d ≤ t) :
    ∃ a b : ℚ, FinitePair a b d t := by
  obtain _|d := d
  · omega
  obtain _|t := t
  · omega
  obtain ⟨a,b,ha,hb,g,h,_⟩ := parameters (Nat.le_of_succ_le_succ ht)
  exact ⟨a,b,ha,hb,Sharp.both_fields ha hb g.ge (by linarith) (by linarith) (by linarith)⟩

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
theorem deterministic (a b : K) {x y z : K × K}
    (hy : Sharp.Step a b x y) (hz : Sharp.Step a b x z) : y = z := hy.2.trans hz.2.symm

omit [IsStrictOrderedRing K] in
theorem nonempty (a b : K) (hb : 0 ≤ b) : ∃ x y, Sharp.Step a b x y :=
  ⟨(b,1),_,⟨le_rfl,hb,by simp⟩,rfl⟩

end SLC.SpectrumFields
