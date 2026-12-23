import SLC.Paper.RootThresholdRate
import SLC.Paper.RootThresholdSeparation

/-!
# The two target comparisons over an arbitrary ordered field

Although the true signed sum is a real number, all column ratios
belong to the rational field. Their comparisons therefore transfer to
every ordered scalar field of the loop.
-/

namespace SLC.RootThreshold
noncomputable section

variable (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem cast_column (a b k : ℕ) :
    column (a : K) b k =
      (((column (a : ℚ) b k).1 : K),((column (a : ℚ) b k).2 : K)) := by
  induction k with
  | zero => simp [column]
  | succ k h =>
    rw [next,next (a : ℚ),h]
    simp only [Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast]

theorem cast_approx (a b k : ℕ) (s : Bool) :
    approx (a : K) b k s = ((approx (a : ℚ) b k s : ℚ) : K) := by
  cases s <;> simp only [approx,lower,upper,Bool.false_eq_true,↓reduceIte,
    cast_column K,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast]

namespace Input
variable {m : ℕ} (P : Input m)

theorem cast_estimate : P.estimate K = (P.estimate ℚ : K) := by
  rw [estimate,estimate,Rat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold choice value
  split
  · exact cast_approx K _ _ _ _
  · rw [Rat.cast_neg,cast_approx K]

theorem estimate_nonpos : P.estimate K ≤ 0 ↔ P.estimate ℝ ≤ 0 := by
  rw [cast_estimate K,cast_estimate ℝ,Rat.cast_nonpos,Rat.cast_nonpos]

theorem estimate_large :
    ((2 : K)⁻¹)^P.k ≤ P.estimate K ↔ ((2 : ℝ)⁻¹)^P.k ≤ P.estimate ℝ := by
  have test (L : Type) [Field L] [LinearOrder L] [IsStrictOrderedRing L] :
      ((2 : L)⁻¹)^P.k ≤ P.estimate L ↔ ((2 : ℚ)⁻¹)^P.k ≤ P.estimate ℚ := by
    rw [cast_estimate]
    simpa only [Rat.cast_pow,Rat.cast_inv,Rat.cast_ofNat] using
      (Rat.cast_le (K := L) (p := ((2 : ℚ)⁻¹)^P.k) (q := P.estimate ℚ))
  exact (test K).trans (test ℝ).symm

theorem separated (hn : P.total ≠ 0) : 1 ≤ |P.total| * (P.u : ℝ)^(2^m-1) := by
  rw [u,Nat.cast_mul]
  apply separation P.a P.sign P.root P.root_sq P.b _ hn
  intro i
  rw [abs_of_nonneg (zero_le_one.trans (P.root_one i))]
  exact (P.root_lt i).le

/-- The strict time test corresponds to the complement of the path test. -/
theorem compare :
    (P.estimate K ≤ 0 ↔ P.total ≤ 0) ∧
    (((2 : K)⁻¹)^P.k ≤ P.estimate K ↔ 0 < P.total) := by
  rw [estimate_nonpos,estimate_large]
  have small (h : P.total ≤ 0) : P.estimate ℝ ≤ 0 := by linarith [P.estimate_error.1]
  have large (h : 0 < P.total) := P.strict_of_bound h (P.separated h.ne')
  have pos : 0 < ((2 : ℝ)⁻¹)^P.k := by positivity
  constructor
  · exact ⟨fun h => le_of_not_gt fun gt => h.not_gt (pos.trans (large gt)),small⟩
  · exact ⟨fun h => lt_of_not_ge fun le => (small le).not_gt (pos.trans_le h),
      fun h => (large h).le⟩

theorem choice_box (i : Fin m) :
    0 ≤ P.choice K i ∧ P.choice K i ≤ P.b :=
  approx_box (by exact_mod_cast P.pos i) (Nat.cast_lt.mpr (P.a_lt i)) P.k_pos (P.sign i)

theorem ratio_iff (i : Fin m) (z : K) :
    let a := (P.a i : K)
    let y := column a P.b P.k
    let w := z • y
    (if P.sign i then w.2 - y.1 else w.1 - a*y.2) = 0 ↔ z = P.choice K i := by
  have ha : (1 : K) ≤ P.a i := by exact_mod_cast P.pos i
  have hb : (P.a i : K) < P.b := Nat.cast_lt.mpr (P.a_lt i)
  have pp := (ratio_bounds ha hb P.k_pos).1
  have qp := (column_pos ha hb P.k).2
  simp only [choice,approx,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  split
  · rw [sub_eq_zero,lower,eq_div_iff qp.ne']
  · rw [sub_eq_zero,upper,eq_div_iff pp.ne']

end Input
end
end SLC.RootThreshold
