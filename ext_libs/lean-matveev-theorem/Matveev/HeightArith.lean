module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# Heights of integers

For a field `K` with admissible absolute values (in particular a number field, where
`totalWeight K = [K : ℚ]`), the logarithmic height of an integer `n` is at most
`totalWeight K · log |n|`. Each archimedean place contributes `log⁺ v(n) ≤ log n`, and the
nonarchimedean places contribute nothing, since `v(n) ≤ 1` there.
-/

@[expose] public section

open Height Real AdmissibleAbsValues

namespace Matveev

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

/-- `h(n) ≤ totalWeight K · log n` for `n : ℕ`. -/
theorem logHeight₁_natCast_le (n : ℕ) : logHeight₁ (n : K) ≤ totalWeight K * log n := by
  rw [Height.logHeight₁_eq]
  have hnonarch : ∑ᶠ v : nonarchAbsVal (K := K), log⁺ (v.val (n : K)) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun v ↦ by
      rw [posLog_eq_zero_iff, abs_of_nonneg (v.val.nonneg _)]
      exact IsNonarchimedean.apply_natCast_le_one (by simp) v.val.map_one
        (isNonarchimedean _ v.prop)
  rw [hnonarch, add_zero]
  calc (archAbsVal.map fun v ↦ log⁺ (v (n : K))).sum
      ≤ (archAbsVal.map fun _ ↦ log (n : ℝ)).sum :=
        Multiset.sum_map_le_sum_map _ _ fun v _ ↦ by
          rw [← log_of_nat_eq_posLog]
          exact posLog_le_posLog (by linarith [v.nonneg (n : K)]) (v.apply_nat_le_self n)
    _ = totalWeight K * log n := by
        rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
        rfl

/-- `h(z) ≤ totalWeight K · log |z|` for `z : ℤ`. -/
theorem logHeight₁_intCast_le (z : ℤ) :
    logHeight₁ (z : K) ≤ totalWeight K * log z.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · simpa using logHeight₁_natCast_le (K := K) n
  · simpa using logHeight₁_natCast_le (K := K) n

end Matveev
