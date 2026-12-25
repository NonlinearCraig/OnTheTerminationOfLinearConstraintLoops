import SLC.Paper.SaturatedPick
import SLC.Paper.SaturatedNecessary

/-! # Polynomial endpoint witnesses for Theorem 24 -/

namespace SLC.Saturated
open Matrix Polynomial Finset Filter Topology
noncomputable section

variable {s : ℕ} {R : Matrix (Fin s) (Fin s) ℝ[X]} {c : Fin s → ℝ} {b t : ℝ}

def Interior (R : Matrix (Fin s) (Fin s) ℝ[X]) :=
  ∀ t : ℝ, 0 < t → t < 1 → ∃ v ∈ feasibleSet R t, ∀ i, 0 < v i

def Cone (R : Matrix (Fin s) (Fin s) ℝ[X]) (c : Fin s → ℝ) (b t : ℝ) :=
  ∃ v, (∀ i, 0 < v i) ∧ R.map (evalRingHom t) *ᵥ v = 0 ∧ b * (∑ i, v i) ≤ c ⬝ᵥ v

theorem Interior.cone (h : Interior R) (lo : 0 < t) (hi : t < 1)
    (above : b < phi R c t) : Cone R c b t := by
  obtain ⟨w, hw, pos⟩ := h t lo hi
  obtain ⟨v, hv, eq, _⟩ := phi_max R c ⟨w, hw⟩
  rw [← eq] at above
  let a := |b - c ⬝ᵥ w| / (c ⬝ᵥ v - b)
  have gap := sub_pos.mpr above
  have nn : 0 ≤ a := div_nonneg (abs_nonneg _) gap.le
  refine ⟨w + a • v, fun i => add_pos_of_pos_of_nonneg (pos i) (mul_nonneg nn (hv.1 i)), ?_, ?_⟩
  · rw [mulVec_add, mulVec_smul, hw.2.1, hv.2.1, smul_zero, zero_add]
  · rw [dotProduct_add, dotProduct_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      hw.2.2, hv.2.2]
    have cancel : a * (c ⬝ᵥ v - b) = |b - c ⬝ᵥ w| := div_mul_cancel₀ _ gap.ne'
    linarith only [cancel, le_abs_self (b - c ⬝ᵥ w)]

private def rows (R : Matrix (Fin s) (Fin s) ℝ[X]) (c : Fin s → ℝ) (b : ℝ) :
    Fin s ⊕ (Fin s × Bool) ⊕ Unit → Parametric.Row s
  | .inl i => ⟨fun j => if j = i then 1 else 0, 1⟩
  | .inr (.inl (i, false)) => ⟨R i, 0⟩
  | .inr (.inl (i, true)) => ⟨fun j => -R i j, 0⟩
  | .inr (.inr _) => ⟨fun i => C (c i - b), 0⟩

theorem Cone.feasible [Nonempty (Fin s)] (h : Cone R c b t) :
    Parametric.Feasible (rows R c b) t := by
  obtain ⟨v, pos, eq, obj⟩ := h
  obtain ⟨j, _, min⟩ := exists_min_image univ v univ_nonempty
  let w := (v j)⁻¹ • v
  have ge (i) : 1 ≤ w i := (le_inv_mul_iff₀ (pos j)).mpr (by rw [mul_one]; exact min i (mem_univ _))
  have zero (i) : ∑ l, (R i l).eval t * w l = 0 := by
    have e : R.map (evalRingHom t) *ᵥ w = 0 := by unfold w; rw [mulVec_smul, eq, smul_zero]
    exact congrFun e i
  have plus : 0 ≤ ∑ i, (c i - b) * w i := by
    have z : 0 ≤ (fun i => c i - b) ⬝ᵥ v := by
      simp only [dotProduct, sub_mul, sum_sub_distrib, ← mul_sum]
      exact sub_nonneg.mpr obj
    change 0 ≤ (fun i => c i - b) ⬝ᵥ ((v j)⁻¹ • v)
    rw [dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (inv_pos.mpr (pos j)).le z
  refine ⟨w, ?_⟩
  rintro (i | ⟨i, _|_⟩ | _)
  all_goals simp [Parametric.gap, rows, apply_ite (Polynomial.eval t), ite_mul,
    neg_mul, zero, ge, plus]

/-- Polynomial functions vanishing on some right neighborhood vanish identically. -/
theorem vanishes {p : ℝ[X]} (zero : ∀ᶠ t in 𝓝[>] (0 : ℝ), p.eval t = 0) : p = 0 := by
  obtain ⟨r, hr, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp zero
  apply Polynomial.eq_of_infinite_eval_eq
  exact (Set.Ioo_infinite hr).mono fun t ht => (h ht : p.eval t = 0).trans eval_zero.symm

private theorem local_raw [Nonempty (Fin s)] (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), Cone R c b t) :
    ∃ y : Fin s → ℝ[X], R *ᵥ y = 0 ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), (∀ i, 0 < (y i).eval t) ∧
        b * (∑ i, (y i).eval t) ≤ c ⬝ᵥ (fun i => (y i).eval t) := by
  obtain ⟨y, D, good⟩ := Parametric.selector (rows R c b) (h.mono fun _ ht => ht.feasible)
  refine ⟨y, ?_, ?_⟩
  · funext i
    apply vanishes
    filter_upwards [good] with t ht
    have a := ht.2 (.inr (.inl (i, false)))
    have b' := ht.2 (.inr (.inl (i, true)))
    simp only [Parametric.scaledGap, rows, zero_mul, zero_sub, neg_mul, sum_neg_distrib,
      neg_neg, eval_neg] at a b'
    exact le_antisymm b' (neg_nonpos.mp a)
  · filter_upwards [good] with t ht
    refine ⟨fun i => ht.1.trans_le ?_, ?_⟩
    · simpa [Parametric.scaledGap, rows, ite_mul, sub_nonpos] using ht.2 (.inl i)
    · have e := ht.2 (.inr (.inr ()))
      simpa [Parametric.scaledGap, rows, eval_finsetSum, sub_mul, dotProduct,
        sum_sub_distrib, ← mul_sum] using e

/-- Remove the highest common power of X before evaluating at zero. -/
private theorem unscale [Nonempty (Fin s)] (y : Fin s → ℝ[X]) (ny : ∀ i, y i ≠ 0) :
    ∃ (d : ℕ) (z : Fin s → ℝ[X]), y = (X : ℝ[X]) ^ d • z ∧ ∃ i, (z i).eval 0 ≠ 0 := by
  let m (i) := (y i).rootMultiplicity 0
  choose w ew nw using fun i => (y i).exists_eq_pow_rootMultiplicity_mul_and_not_dvd (ny i) 0
  obtain ⟨i, _, min⟩ := exists_min_image univ m univ_nonempty
  refine ⟨m i, fun j => X ^ (m j - m i) * w j, ?_, i, ?_⟩
  · funext j
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← pow_add,
      Nat.add_sub_of_le (min j (mem_univ j))]
    simpa only [m, map_zero, sub_zero] using ew j
  · simpa only [Nat.sub_self, pow_zero, one_mul, dvd_iff_isRoot, IsRoot] using nw i

/-- A polynomial kernel column, positive on a whole right neighborhood,
with a nonvanishing coordinate sum and the desired weak bound at zero. -/
theorem endpoint [Nonempty (Fin s)] (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), Cone R c b t) :
    ∃ z : Fin s → ℝ[X], R *ᵥ z = 0 ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, 0 < (z i).eval t) ∧
      0 < (∑ i, (z i).eval 0) ∧ b * (∑ i, (z i).eval 0) ≤ c ⬝ᵥ (fun i => (z i).eval 0) := by
  obtain ⟨y, eq, good⟩ := local_raw h
  obtain ⟨t, atT, _⟩ := good.exists
  have ny (i) : y i ≠ 0 := fun z => (atT i).ne' (by rw [z, eval_zero])
  obtain ⟨d, z, rfl, j, nz⟩ := unscale y ny
  have ok : ∀ᶠ t in 𝓝[>] (0 : ℝ), (∀ i, 0 < (z i).eval t) ∧
      b * (∑ i, (z i).eval t) ≤ c ⬝ᵥ (fun i => (z i).eval t) := by
    have plus : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    filter_upwards [plus, good] with u hu g
    have p := pow_pos hu d
    simp only [Pi.smul_apply, smul_eq_mul, eval_mul, eval_pow, eval_X,
      mul_pos_iff_of_pos_left p, ← Finset.mul_sum] at g
    refine ⟨g.1, (mul_le_mul_iff_right₀ p).mp ?_⟩
    rw [mul_left_comm, ← smul_eq_mul _ (c ⬝ᵥ _), ← dotProduct_smul]
    exact g.2
  have nn (i) : 0 ≤ (z i).eval 0 :=
    ge_of_tendsto (z i).continuousAt.continuousWithinAt (ok.mono fun _ g => (g.1 i).le)
  refine ⟨z, ?_, ok.mono (fun _ g => g.1), ?_, ?_⟩
  · rw [mulVec_smul] at eq
    funext i
    exact (mul_eq_zero.mp (show X ^ d * (R *ᵥ z) i = 0 from congrFun eq i)).resolve_left
      (pow_ne_zero _ X_ne_zero)
  · exact (lt_of_le_of_ne (nn j) nz.symm).trans_le (single_le_sum (fun i _ => nn i) (mem_univ _))
  · have lhs : Continuous (fun t => b * ∑ i, (z i).eval t) :=
      continuous_const.mul (continuous_finsetSum Finset.univ (fun i _ => (z i).continuous))
    have rhs : Continuous (fun t => c ⬝ᵥ (fun i => (z i).eval t)) := by
      simpa only [dotProduct, Pi.mul_apply] using
        (continuous_finsetSum Finset.univ fun i _ => continuous_const.mul (z i).continuous)
    exact le_of_tendsto_of_tendsto (lhs.continuousWithinAt) (rhs.continuousWithinAt)
      (ok.mono fun _ g => g.2)

def LocalLeft (R : Matrix (Fin s) (Fin s) ℝ[X]) (z : Fin s → ℝ[X]) : Prop :=
  R *ᵥ z = 0 ∧ (∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, 0 < (z i).eval t)

theorem Interior.ranking_left [Nonempty (Fin s)] (inter : Interior R)
    (h : ∃ y : ℝ, 0 < y ∧ Tendsto (phi R c) (𝓝[>] 0) (𝓝 y)) :
    ∃ z, LocalLeft R z ∧ 0 < c ⬝ᵥ (fun i => (z i).eval 0) := by
  obtain ⟨y, yp, lim⟩ := h
  obtain ⟨b, bp, by'⟩ := exists_between yp
  have ok : ∀ᶠ t in 𝓝[>] (0 : ℝ), Cone R c b t := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1),
      lim.eventually (lt_mem_nhds by')] with u hu above
    exact inter.cone hu.1 hu.2 above
  obtain ⟨z, eq, near, ps, obj⟩ := endpoint ok
  exact ⟨z, ⟨eq, near⟩, (mul_pos bp ps).trans_le obj⟩

theorem Interior.left [Nonempty (Fin s)] (inter : Interior R) : ∃ z, LocalLeft R z := by
  have ok : ∀ᶠ t in 𝓝[>] (0 : ℝ), Cone R 0 0 t := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with u hu
    obtain ⟨w, hw, hp⟩ := inter u hu.1 hu.2
    exact ⟨w, hp, hw.2.1, by simp⟩
  obtain ⟨z, eq, near, _⟩ := endpoint ok
  exact ⟨z, eq, near⟩

end
end SLC.Saturated
