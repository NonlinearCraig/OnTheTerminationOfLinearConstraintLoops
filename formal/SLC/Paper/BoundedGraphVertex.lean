import SLC.Paper.BoundedGraphLP
import SLC.Paper.SignsDensity

/-!
# Height of vertices of an integral polyhedron

A vertex is a feasible point which is never the midpoint of distinct
feasible points. The active equalities uniquely determine the vertex.
Apply rational feasibility to those equalities and take a short integral
representation with a single positive denominator.
-/

namespace SLC.BoundedGraph.Vertex

open IntegerHull.Box Finset
variable {K I C : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Fintype I] [Fintype C]

def eval (M : I → C → ℤ) (x : C → K) (i : I) : K := ∑ j, (M i j:K) * x j

def sat (M : I → C → ℤ) (c : I → ℤ) (x : C → K) := ∀ i, (c i:K) ≤ eval M x i

def extreme (M : I → C → ℤ) (c : I → ℤ) (x : C → K) :=
  sat M c x ∧ ∀ v : C → K, sat M c (x+v) → sat M c (x-v) → v = 0

variable {M : I → C → ℤ} {c : I → ℤ} {x : C → K}

/-- Move by a sufficiently small amount in both directions along an
arbitrary vector that leaves all active rows unchanged. -/
theorem unique (vtx : extreme M c x) (y : C → K)
    (eq : ∀ i, eval M x i = c i → eval M y i = c i) : y = x := by
  classical
  let v := y - x
  have flat (i : I) (e : eval M x i = c i) : eval M v i = 0 := by
    simp only [v,eval,Pi.sub_apply,mul_sub,sum_sub_distrib,sub_eq_zero]
    exact (eq i e).trans e.symm
  let T := univ.filter fun i => eval M v i ≠ 0
  have step : ∃ t : K, 0 < t ∧ ∀ i, |t * eval M v i| ≤ eval M x i - c i := by
    by_cases h : T.Nonempty
    · let f (i) := (eval M x i - c i) / |eval M v i|
      obtain ⟨k,hk,least⟩ := exists_min_image T f h
      have ne := (mem_filter.mp hk).2
      have pos : 0 < f k := div_pos (sub_pos.mpr
        (lt_of_le_of_ne' (vtx.1 k) (fun e => ne (flat k e)))) (abs_pos.mpr ne)
      refine ⟨f k,pos,fun i => ?_⟩
      by_cases zero : eval M v i = 0
      · simpa only [zero,mul_zero,abs_zero] using sub_nonneg.mpr (vtx.1 i)
      rw [abs_mul,abs_of_pos pos]
      exact (le_div_iff₀ (abs_pos.mpr zero)).mp (least i (mem_filter.mpr ⟨mem_univ _,zero⟩))
    refine ⟨1,zero_lt_one,fun i => ?_⟩
    have zero : eval M v i = 0 := by_contra fun no => h ⟨i,mem_filter.mpr ⟨mem_univ _,no⟩⟩
    simpa only [zero,mul_zero,abs_zero] using sub_nonneg.mpr (vtx.1 i)
  obtain ⟨t,ht,bound⟩ := step
  have add (i) : eval M (x + t • v) i = eval M x i + t * eval M v i := by
    simp only [eval,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib,mul_sum]
    exact congrArg (_ + ·) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)
  have sub (i) : eval M (x - t • v) i = eval M x i - t * eval M v i := by
    simp only [eval,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,sum_sub_distrib,mul_sum]
    exact congrArg (_ - ·) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)
  have zero : t • v = 0 := by
    apply vtx.2
    · intro i
      rw [add]
      linarith only [(abs_le.mp (bound i)).1]
    intro i
    rw [sub]
    linarith only [(abs_le.mp (bound i)).2]
  exact sub_eq_zero.mp ((smul_eq_zero.mp zero).resolve_left ht.ne')

/-- A small solution over any ordered field, using integer data. -/
theorem small_system (M : I → C → ℤ) (c : I → ℤ) (H : ℕ) (pos : 1 ≤ H)
    (hm : ∀ i j, (M i j).natAbs ≤ H) (hc : ∀ i, (c i).natAbs ≤ H)
    (ok : sat M c x) :
    ∃ q : ℕ, 0 < q ∧ q ≤ radius (2*Fintype.card C+1) H ∧
      ∃ u : C → ℤ, (∀ j, (u j).natAbs ≤ radius (2*Fintype.card C+1) H) ∧
        sat M c (fun j => (u j:K) / q) := by
  have feas := SLC.Paper.rational_feasible (fun i j => (M i j:ℚ)) (fun i => (c i:ℚ)) x
    (by simpa only [sat, eval, Rat.cast_intCast] using ok)
  obtain ⟨q,hq,size,u,small,rows⟩ := small_feasible_bounded M c H pos hm hc feas
  refine ⟨q,hq,size,u,small,fun i => ?_⟩
  unfold eval
  simp only [div_eq_mul_inv,← mul_assoc,← sum_mul]
  rw [← div_eq_mul_inv,le_div_iff₀ (Nat.cast_pos.mpr hq),mul_comm]
  simpa only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_sum]
    using (Rat.cast_le (K := K)).mpr (rows i)

theorem small_vertex (M : I → C → ℤ) (c : I → ℤ) (H : ℕ) (pos : 1 ≤ H)
    (hm : ∀ i j, (M i j).natAbs ≤ H) (hc : ∀ i, (c i).natAbs ≤ H)
    (vtx : extreme M c x) :
    ∃ q : ℕ, 0 < q ∧ q ≤ radius (2*Fintype.card C+1) H ∧
      ∃ u : C → ℤ, (∀ j, (u j).natAbs ≤ radius (2*Fintype.card C+1) H) ∧
        ∀ j, x j = (u j:K) / q := by
  classical
  let T := {i : I // eval M x i = c i}
  let A : T ⊕ T → C → ℤ := Sum.elim (fun i => M i.val) (fun i => -M i.val)
  let b : T ⊕ T → ℤ := Sum.elim (fun i => c i.val) (fun i => -c i.val)
  have iff_eq (y : C → K) : sat A b y ↔ ∀ i, eval M x i = c i → eval M y i = c i := by
    have lo (i : T) : eval A y (.inr i) = -eval M y i.val := by
      simp only [eval,A,Sum.elim_inr,Pi.neg_apply,Int.cast_neg,neg_mul,sum_neg_distrib]
    constructor
    · intro h i hi
      let t : T := ⟨i,hi⟩
      have le := h (.inr t)
      rw [lo,show b (.inr t) = -c i from rfl,Int.cast_neg,neg_le_neg_iff] at le
      exact le_antisymm le (h (.inl t))
    intro h
    rintro (i|i)
    · exact (h _ i.property).ge
    rw [lo,show b (.inr i) = -c i.val from rfl,Int.cast_neg,neg_le_neg_iff]
    exact (h _ i.property).le
  obtain ⟨q,hq,size,u,small,ok⟩ := small_system A b H pos
    (by rintro (i|i) j <;> simpa [A] using hm i.val j)
    (by rintro (i|i) <;> simpa [b] using hc i.val)
    ((iff_eq x).mpr fun i e => e)
  exact ⟨q,hq,size,u,small,fun j => congrFun (unique vtx _ ((iff_eq _).mp ok)).symm j⟩

end SLC.BoundedGraph.Vertex
