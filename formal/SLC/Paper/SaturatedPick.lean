import SLC.Paper.SaturatedEliminate

/-!
# Polynomial selectors at an endpoint

For a finite family of affine inequalities with polynomial coefficients,
an eventually nonempty fiber admits a rational-function solution valid on
a whole punctured interval. We keep the positive denominator explicitly.
-/

namespace SLC.Saturated.Parametric
open Polynomial Finset Filter Topology
noncomputable section

variable {I : Type} [Fintype I] {n : ℕ}

private theorem cut (f g : I → ℝ) (flat : ∀ i, f i = 0 → g i ≤ 0)
    (pairs : ∀ i j, 0 < f i → f j < 0 → (-f j) * g i + f i * g j ≤ 0) :
    (∀ i, g i ≤ 0) ∨
    ∃ j, (0 < f j ∧ ∀ i, f j * g i ≤ g j * f i) ∨
      (0 < -f j ∧ ∀ i, -f j * g i ≤ -g j * f i) := by
  classical
  let lower := univ.filter fun i => 0 < f i
  let upper := univ.filter fun i => f i < 0
  let ratio i := g i / f i
  by_cases hl : lower.Nonempty
  · obtain ⟨j, hj, top⟩ := exists_max_image lower ratio hl
    have pos := (mem_filter.mp hj).2
    refine .inr ⟨j, .inl ⟨pos, fun i => ?_⟩⟩
    rcases lt_trichotomy (f i) 0 with neg | zero | hi
    · linarith only [pairs j i pos neg]
    · rw [zero, mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos pos.le (flat i zero)
    · rw [mul_comm (f j)]
      exact (div_le_div_iff₀ hi pos).mp (top i (mem_filter.mpr ⟨mem_univ _, hi⟩))
  · have nonpos (i) : f i ≤ 0 := le_of_not_gt fun h =>
      hl ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    by_cases hu : upper.Nonempty
    · obtain ⟨j, hj, low⟩ := exists_min_image upper ratio hu
      have neg := (mem_filter.mp hj).2
      refine .inr ⟨j, .inr ⟨neg_pos.mpr neg, fun i => ?_⟩⟩
      rcases (nonpos i).eq_or_lt with zero | hi
      · rw [zero, mul_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr neg.le) (flat i zero)
      · have e := (le_div_iff_of_neg hi).mp (low i (mem_filter.mpr ⟨mem_univ _, hi⟩))
        have h := mul_le_mul_of_nonpos_right e neg.le
        rw [mul_right_comm (ratio j), show ratio j * f j = g j from div_mul_cancel₀ _ neg.ne] at h
        linarith only [h]
    · refine .inl fun i => flat i ?_
      exact le_antisymm (nonpos i) (le_of_not_gt fun hi =>
        hu ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩)

private def candidate (f g : I → ℝ[X]) : Option (I × Bool) → ℝ[X] × ℝ[X]
  | none => (0, 1)
  | some (j, false) => (g j, f j)
  | some (j, true) => (-g j, -f j)

private theorem one_variable (f g : I → ℝ[X])
    (ok : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (∀ i, (f i).eval t = 0 → (g i).eval t ≤ 0) ∧
      ∀ i j, 0 < (f i).eval t → (f j).eval t < 0 →
        -(f j).eval t * (g i).eval t + (f i).eval t * (g j).eval t ≤ 0) :
    ∃ a b : ℝ[X], ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < b.eval t ∧
      ∀ i, b.eval t * (g i).eval t ≤ a.eval t * (f i).eval t := by
  classical
  let A j := (candidate f g j).1
  let B j := (candidate f g j).2
  let valid (j) (t : ℝ) := 0 < (B j).eval t ∧
    ∀ i, (B j).eval t * (g i).eval t ≤ (A j).eval t * (f i).eval t
  have stable (j) : Stable (valid j) := by
    obtain ⟨p, hp⟩ := positive (B j)
    choose q hq using fun i => positive (B j * g i - A j * f i)
    refine ⟨p ∧ ∀ i, ¬ q i, ?_⟩
    filter_upwards [hp, Filter.eventually_all.mpr hq] with t pt qt
    simp only [valid, pt, ← qt, eval_sub, eval_mul, not_lt, sub_nonpos]
  choose result settled using stable
  obtain ⟨t, ⟨flat, pair⟩, atT⟩ := (ok.and (Filter.eventually_all.mpr settled)).exists
  have possible : ∃ j, valid j t := by
    rcases cut _ _ flat pair with all | ⟨j, hp | hn⟩
    · exact ⟨none, by simpa [valid, A, B, candidate] using all⟩
    · exact ⟨some (j, false), hp⟩
    · exact ⟨some (j, true), by simpa [valid, A, B, candidate] using hn⟩
  obtain ⟨j, hj⟩ := possible
  exact ⟨A j, B j, (settled j).mono fun _ eq => eq.mpr ((atT j).mp hj)⟩

def scaledGap (u : Row n) (y : Fin n → ℝ[X]) (D : ℝ[X]) : ℝ[X] :=
  u.b * D - ∑ i, u.a i * y i

theorem scaled_tail (u : Row (n+1)) (y : Fin n → ℝ[X]) (D a b : ℝ[X]) :
    scaledGap u (Fin.cons a (fun i => b * y i)) (b * D) =
      b * scaledGap (tail u) y D - a * u.a 0 := by
  simp only [scaledGap, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, tail]
  have eq : ∑ j : Fin n, u.a j.succ * (b * y j) = b * ∑ j : Fin n, u.a j.succ * y j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [eq]
  ring

theorem scaled_merge (u v : Row (n+1)) (y : Fin n → ℝ[X]) (D : ℝ[X]) :
    scaledGap (merge u v) y D = -(v.a 0) * scaledGap (tail u) y D +
      u.a 0 * scaledGap (tail v) y D := by
  simp only [scaledGap, tail, merge, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

/-- One polynomial tuple and one positive denominator work simultaneously
on a right neighborhood. There is no bound on the degrees in this lemma. -/
theorem selector (u : I → Row n) (ok : ∀ᶠ t in 𝓝[>] (0 : ℝ), Feasible u t) :
    ∃ (y : Fin n → ℝ[X]) (D : ℝ[X]), ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < D.eval t ∧ ∀ i, (scaledGap (u i) y D).eval t ≤ 0 := by
  classical
  induction n generalizing I with
  | zero =>
    refine ⟨0, 1, ?_⟩
    filter_upwards [ok] with t ht
    obtain ⟨x, hx⟩ := ht
    exact ⟨by simp, fun i => by simpa [gap, scaledGap] using hx i⟩
  | succ n ih =>
    choose pos ep using fun i => positive ((u i).a 0)
    choose neg en using fun i => positive (-((u i).a 0))
    let Z := {i : I // ¬ pos i ∧ ¬ neg i}
    let P := {i : I // pos i}
    let M := {i : I // neg i}
    let next : Z ⊕ (P × M) → Row n := Sum.elim (fun i => tail (u i.val))
      (fun p => merge (u p.1.val) (u p.2.val))
    have signs : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i,
        (0 < ((u i).a 0).eval t ↔ pos i) ∧ (((u i).a 0).eval t < 0 ↔ neg i) := by
      filter_upwards [Filter.eventually_all.mpr ep, Filter.eventually_all.mpr en] with t hp hn
      exact fun i => ⟨hp i, by simpa only [eval_neg, neg_pos] using hn i⟩
    have reduced : ∀ᶠ t in 𝓝[>] (0 : ℝ), Feasible next t := by
      filter_upwards [signs, ok] with t sig ht
      obtain ⟨x, hx⟩ := ht
      have g (i) := (split_gap _ _ _).mp (hx i)
      refine ⟨fun i => x i.succ, ?_⟩
      rintro (z | ⟨i, j⟩)
      · have eq := le_antisymm (le_of_not_gt fun gt => z.property.1 ((sig z.val).1.mp gt))
          (le_of_not_gt fun lt => z.property.2 ((sig z.val).2.mp lt))
        simpa only [next, Sum.elim_inl, eq, mul_zero] using g z.val
      · have pi := (sig i.val).1.mpr i.property
        have nj := (sig j.val).2.mpr j.property
        rw [show next (.inr (i,j)) = merge (u i.val) (u j.val) from rfl, merge_gap]
        linarith only [mul_le_mul_of_nonneg_left (g i.val) (neg_nonneg.mpr nj.le),
          mul_le_mul_of_nonneg_left (g j.val) pi.le]
    obtain ⟨y, D, good⟩ := ih next reduced
    let f i := (u i).a 0
    let g i := scaledGap (tail (u i)) y D
    have valid : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (∀ i, (f i).eval t = 0 → (g i).eval t ≤ 0) ∧
        ∀ i j, 0 < (f i).eval t → (f j).eval t < 0 →
          -(f j).eval t * (g i).eval t + (f i).eval t * (g j).eval t ≤ 0 := by
      filter_upwards [signs, good] with t sig h
      constructor
      · exact fun i e => h.2 (.inl ⟨i, fun p => ((sig i).1.mpr p).ne' e,
          fun p => ((sig i).2.mpr p).ne e⟩)
      · intro i j pi nj
        have law : (scaledGap (merge (u i) (u j)) y D).eval t ≤ 0 :=
          h.2 (.inr (⟨i, (sig i).1.mp pi⟩, ⟨j, (sig j).2.mp nj⟩))
        simpa only [scaled_merge, eval_add, eval_neg, eval_mul] using law
    obtain ⟨a, b, bounds⟩ := one_variable f g valid
    refine ⟨Fin.cons a (fun i => b * y i), b * D, ?_⟩
    filter_upwards [good, bounds] with t h hb
    refine ⟨by rw [eval_mul]; exact mul_pos hb.1 h.1, fun i => ?_⟩
    rw [scaled_tail, eval_sub, eval_mul, eval_mul, sub_nonpos]
    exact hb.2 i

end
end SLC.Saturated.Parametric
