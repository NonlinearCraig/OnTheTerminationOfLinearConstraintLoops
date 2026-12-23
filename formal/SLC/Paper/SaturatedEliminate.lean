import SLC.Paper.SaturatedLemma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-!
# Stability of univariate polynomial linear feasibility near zero

For each fixed threshold on the objective, Fourier–Motzkin elimination
produces finitely many univariate sign tests. This proves existence of
the right limit in the necessity direction of Theorem 24 without any
unproved hypotheses about optimal bases.
-/

namespace SLC.Saturated.Parametric
open Polynomial Finset Filter Topology
noncomputable section

def Stable (p : ℝ → Prop) : Prop := ∃ q : Prop, ∀ᶠ t in 𝓝[>] (0 : ℝ), p t ↔ q

theorem positive (p : ℝ[X]) : Stable (fun t => 0 < p.eval t) := by
  by_cases z : p = 0
  · exact ⟨False, Eventually.of_forall (fun _ => by simp [z])⟩
  obtain ⟨q, e, nz⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd z 0
  have ne : q.eval 0 ≠ 0 := by simpa only [dvd_iff_isRoot, IsRoot] using nz
  have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have equiv : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < p.eval t ↔ 0 < q.eval t := by
    filter_upwards [pos] with t ht
    rw [e, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_zero,
      mul_pos_iff_of_pos_left (pow_pos ht _)]
  rcases ne.lt_or_gt with neg | gt
  · refine ⟨False, ?_⟩
    have later := (q.continuousAt.eventually (gt_mem_nhds neg)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    filter_upwards [equiv, later] with t ht h
    exact ht.trans (iff_false_intro (not_lt_of_ge h.le))
  · refine ⟨True, ?_⟩
    have later := (q.continuousAt.eventually (lt_mem_nhds gt)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    filter_upwards [equiv, later] with t ht h
    exact ht.trans (iff_true_intro h)

variable {I : Type} [Fintype I] {n : ℕ}

private theorem interval (f g : I → ℝ)
    (flat : ∀ i, f i = 0 → g i ≤ 0)
    (pairs : ∀ i j, 0 < f i → f j < 0 → (-f j) * g i + f i * g j ≤ 0) :
    ∃ t : ℝ, ∀ i, g i ≤ t * f i := by
  classical
  let lower := univ.filter fun i => 0 < f i
  let upper := univ.filter fun i => f i < 0
  let cut (i) := g i / f i
  by_cases hl : lower.Nonempty
  · obtain ⟨j, hj, top⟩ := exists_max_image lower cut hl
    have hj' := (mem_filter.mp hj).2
    refine ⟨cut j, fun i => ?_⟩
    rcases lt_trichotomy (f i) 0 with hi | hi | hi
    · apply (mul_le_mul_iff_left₀ hj').mp
      rw [mul_right_comm (cut j), show cut j * f j = g j from div_mul_cancel₀ _ hj'.ne']
      linarith only [pairs j i hj' hi]
    · rw [hi, mul_zero]
      exact flat i hi
    · exact (div_le_iff₀ hi).mp (top i (mem_filter.mpr ⟨mem_univ _, hi⟩))
  · have nonpos (i) : f i ≤ 0 := le_of_not_gt fun h =>
      hl ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    by_cases hu : upper.Nonempty
    · obtain ⟨j, _, low⟩ := exists_min_image upper cut hu
      refine ⟨cut j, fun i => ?_⟩
      rcases (nonpos i).eq_or_lt with hi | hi
      · rw [hi, mul_zero]
        exact flat i hi
      · exact (le_div_iff_of_neg hi).mp (low i (mem_filter.mpr ⟨mem_univ _, hi⟩))
    · refine ⟨0, fun i => ?_⟩
      rw [zero_mul]
      exact flat i (le_antisymm (nonpos i) (le_of_not_gt fun hi =>
        hu ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩))

structure Row (n : ℕ) where
  a : Fin n → ℝ[X]
  b : ℝ[X]

def gap (u : Row n) (t : ℝ) (x : Fin n → ℝ) :=
  u.b.eval t - ∑ i, (u.a i).eval t * x i

def Feasible (u : I → Row n) (t : ℝ) : Prop := ∃ x, ∀ i, gap (u i) t x ≤ 0

def tail (u : Row (n+1)) : Row n := ⟨fun i => u.a i.succ, u.b⟩

def merge (u v : Row (n+1)) : Row n :=
  ⟨fun i => -(v.a 0) * u.a i.succ + u.a 0 * v.a i.succ,
    -(v.a 0) * u.b + u.a 0 * v.b⟩

theorem split_gap (u : Row (n+1)) (t : ℝ) (x : Fin (n+1) → ℝ) :
    gap u t x ≤ 0 ↔ gap (tail u) t (fun i => x i.succ) ≤ x 0 * (u.a 0).eval t := by
  simp only [gap, Fin.sum_univ_succ, tail]
  constructor <;> intro e <;> linarith

theorem merge_gap (u v : Row (n+1)) (t : ℝ) (x : Fin n → ℝ) :
    gap (merge u v) t x = -(v.a 0).eval t * gap (tail u) t x +
      (u.a 0).eval t * gap (tail v) t x := by
  simp only [gap, tail, merge, eval_add, eval_mul, eval_neg, add_mul,
    Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

theorem feasible_stable (u : I → Row n) : Stable (Feasible u) := by
  classical
  induction n generalizing I with
  | zero =>
    choose q eq using fun i => positive (u i).b
    refine ⟨∀ i, ¬ q i, ?_⟩
    filter_upwards [Filter.eventually_all.mpr eq] with t ht
    simp only [Feasible, gap, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    exact ⟨fun ⟨_, h⟩ i p => (h i).not_gt ((ht i).mpr p),
      fun h => ⟨0, fun i => le_of_not_gt fun p => h i ((ht i).mp p)⟩⟩
  | succ n ih =>
    choose pos ep using fun i => positive ((u i).a 0)
    choose neg en using fun i => positive (-((u i).a 0))
    let Z := {i : I // ¬ pos i ∧ ¬ neg i}
    let P := {i : I // pos i}
    let M := {i : I // neg i}
    let next : Z ⊕ (P × M) → Row n := Sum.elim (fun i => tail (u i.val))
      (fun p => merge (u p.1.val) (u p.2.val))
    obtain ⟨q, hq⟩ := ih next
    refine ⟨q, ?_⟩
    filter_upwards [Filter.eventually_all.mpr ep, Filter.eventually_all.mpr en, hq]
      with t hp hn h
    refine Iff.trans ?_ h
    have hneg (i) : ((u i).a 0).eval t < 0 ↔ neg i := by
      simpa only [eval_neg, neg_pos] using hn i
    constructor
    · rintro ⟨x, hx⟩
      have g (i) := (split_gap _ _ _).mp (hx i)
      refine ⟨fun j => x j.succ, ?_⟩
      rintro (z | ⟨i, j⟩)
      · have eq := le_antisymm (le_of_not_gt fun gt => z.property.1 ((hp z.val).mp gt))
          (le_of_not_gt fun lt => z.property.2 ((hneg z.val).mp lt))
        simpa only [next, Sum.elim_inl, eq, mul_zero] using g z.val
      · have posi := (hp i.val).mpr i.property
        have negj := (hneg j.val).mpr j.property
        rw [show next (.inr (i,j)) = merge (u i.val) (u j.val) from rfl, merge_gap]
        linarith only [mul_le_mul_of_nonneg_left (g i.val) (neg_nonneg.mpr negj.le),
          mul_le_mul_of_nonneg_left (g j.val) posi.le]
    · rintro ⟨x, hx⟩
      have flat (i) (e : ((u i).a 0).eval t = 0) : gap (tail (u i)) t x ≤ 0 :=
        hx (.inl ⟨i, fun p => ((hp i).mpr p).ne' e, fun p => ((hneg i).mpr p).ne e⟩)
      have pair (i j) (pi : 0 < ((u i).a 0).eval t) (nj : ((u j).a 0).eval t < 0) :=
        hx (.inr (⟨i, (hp i).mp pi⟩, ⟨j, (hneg j).mp nj⟩))
      obtain ⟨y, hy⟩ := interval (fun i => ((u i).a 0).eval t)
        (fun i => gap (tail (u i)) t x) flat (fun i j pi nj => by
          rw [← merge_gap]
          exact pair i j pi nj)
      refine ⟨Fin.cons y x, fun i => (split_gap _ _ _).mpr ?_⟩
      simpa only [Fin.cons_zero, Fin.cons_succ] using hy i

end
end SLC.Saturated.Parametric
