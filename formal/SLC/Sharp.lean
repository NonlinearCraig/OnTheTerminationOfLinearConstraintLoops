import SLC.SharpInteger

/-! Theorem 36. Floor values are computed once over the rational parameters. -/

namespace SLC.Sharp

theorem both_fields {a b : ℚ} (ha : 1 ≤ a) (hb : 0 ≤ b) {d t : ℕ}
    (hd : (d : ℚ) ≤ (a-1)*b) (hd' : (a-1)*b < d+1)
    (ht : (t : ℚ) ≤ a*b) (ht' : a*b < t+1) :
    Exact a b (d+1) (t+1) ∧ Exact (a : ℝ) (b : ℝ) (d+1) (t+1) ∧
    SharedRank a b (d+1) := by
  have h := exact_of_bounds ha hb hd hd' ht ht'
  refine ⟨h,exact_of_bounds (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hd) (by exact_mod_cast hd') (by exact_mod_cast ht)
    (by exact_mod_cast ht'), (shared_rank ha hb _).mpr ?_⟩
  exact ((fields ha hb).1 _).mp ((h.1 _).mpr le_rfl)

/-- The field formulas with one optimal rational tuple for both domains. -/
theorem theorem36 {a b : ℚ} (ha : 1 ≤ a) (hb : 0 ≤ b) :
    Exact a b (⌊(a-1)*b⌋₊+1) (⌊a*b⌋₊+1) ∧
    Exact (a : ℝ) (b : ℝ) (⌊(a-1)*b⌋₊+1) (⌊a*b⌋₊+1) ∧
    SharedRank a b (⌊(a-1)*b⌋₊+1) :=
  both_fields ha hb (Nat.floor_le (mul_nonneg (sub_nonneg.mpr ha) hb))
    (Nat.lt_floor_add_one _) (Nat.floor_le (mul_nonneg (zero_le_one.trans ha) hb))
    (Nat.lt_floor_add_one _)

/-- The adjacent depth and runtime formulas hold for every natural M,
including the degenerate guard at M = 0. -/
theorem theorem36_integer (M : ℕ) :
    Exact (2:ℚ) M (M+1) (2*M+1) ∧ Exact (2:ℝ) M (M+1) (2*M+1) ∧
    (∀ k, ZRank M k ↔ M+1 ≤ k+1) ∧
    ∀ t, (∃ x, PathFrom (ZStep M) x t) ↔ t ≤ 2*M+1 := by
  have h := both_fields (a := 2) (b := M) (d := M) (t := 2*M)
    (by norm_num) (Nat.cast_nonneg _) (by linarith) (by linarith) (by simp) (by simp)
  exact ⟨h.1,by simpa using h.2.1,integers M⟩

end SLC.Sharp
