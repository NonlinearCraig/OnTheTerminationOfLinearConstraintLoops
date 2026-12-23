import SLC.Paper.Hull
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation

/-!
# An executable rational feasibility test

Eliminate the first coordinate. All tight lower/upper pairs are retained.
Rows not used at a step become zero rows so their indexing remains finite
without any search. The algorithm is for decidability, with no time claim.
-/

namespace SLC.RationalLP
open Chain Finset
variable {n : ℕ} {I : Type} [Fintype I]

private theorem fit (f g : I → ℚ)
    (flat : ∀ i, f i = 0 → g i ≤ 0)
    (pairs : ∀ i j, 0 < f i → f j < 0 → -f j * g i + f i * g j ≤ 0) :
    ∃ t : ℚ, ∀ i, g i ≤ t * f i := by
  let l := univ.filter fun i => 0 < f i
  let u := univ.filter fun i => f i < 0
  let cut (i : I) := g i / f i
  have ok : ∃ t, (∀ i ∈ l, cut i ≤ t) ∧ ∀ j ∈ u, t ≤ cut j := by
    by_cases h : l.Nonempty
    · obtain ⟨i,hi,big⟩ := exists_max_image l cut h
      have pos := (mem_filter.mp hi).2
      refine ⟨cut i,big,fun j hj => ?_⟩
      have neg := (mem_filter.mp hj).2
      apply (le_div_iff_of_neg neg).mpr
      apply (mul_le_mul_iff_of_pos_right pos).mp
      rw [mul_right_comm (cut i) (f j) (f i),show cut i * f i = g i from div_mul_cancel₀ _ pos.ne']
      linarith only [pairs i j pos neg]
    · by_cases hu : u.Nonempty
      · obtain ⟨j,_,small⟩ := exists_min_image u cut hu
        exact ⟨cut j,fun i hi => (h ⟨i,hi⟩).elim,small⟩
      · exact ⟨0,fun i hi => (h ⟨i,hi⟩).elim,fun j hj => (hu ⟨j,hj⟩).elim⟩
  obtain ⟨t,lo,up⟩ := ok
  refine ⟨t,fun i => ?_⟩
  rcases lt_trichotomy (f i) 0 with h|h|h
  · exact (le_div_iff_of_neg h).mp (up i (mem_filter.mpr ⟨mem_univ _,h⟩))
  · rw [h,mul_zero]
    exact flat i h
  · exact (div_le_iff₀ h).mp (lo i (mem_filter.mpr ⟨mem_univ _,h⟩))

def reduce (f g : I → ℚ) : I ⊕ I × I → ℚ
  | .inl i => if f i = 0 then g i else 0
  | .inr (i,j) => if 0 < f i ∧ f j < 0 then -f j * g i + f i * g j else 0

theorem eliminate (f g : I → ℚ) :
    (∃ t : ℚ, ∀ i, g i ≤ t * f i) ↔ ∀ r, reduce f g r ≤ 0 := by
  constructor
  · rintro ⟨t,ht⟩ (i|⟨i,j⟩)
    · simp only [reduce]
      split
      · rename_i h
        simpa [h] using ht i
      · exact le_rfl
    · simp only [reduce]
      split
      · rename_i h
        linarith only [mul_le_mul_of_nonneg_left (ht i) (neg_nonneg.mpr h.2.le),
          mul_le_mul_of_nonneg_left (ht j) h.1.le]
      · exact le_rfl
  · intro h
    exact fit _ _ (fun i e => by simpa [reduce,e] using h (.inl i))
      fun i j hi hj => by simpa [reduce,hi,hj] using h (.inr (i,j))

def Feasible (A : I → Fin n → ℚ) (c : I → ℚ) := ∃ x, ∀ i, c i ≤ row (A i) x

def shorter (A : I → Fin (n+1) → ℚ) (r : I ⊕ I × I) (j : Fin n) :=
  reduce (fun i => A i 0) (fun i => A i j.succ) r

theorem shorter_iff (A : I → Fin (n+1) → ℚ) (c : I → ℚ) :
    Feasible A c ↔ Feasible (shorter A) (reduce (fun i => A i 0) c) := by
  let f (i) := A i 0
  let g (x : Fin n → ℚ) i := c i - row (fun j : Fin n => A i j.succ) x
  have step (x : Fin n → ℚ) (t : ℚ) (i : I) :
      c i ≤ row (A i) (Fin.cons t x) ↔ g x i ≤ t * f i := by
    simp only [g,f,row_apply,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    constructor <;> intro h <;> linarith
  have eval (x : Fin n → ℚ) (r : I ⊕ I × I) :
      reduce f (g x) r = reduce f c r - row (shorter A r) x := by
    rcases r with i|⟨i,j⟩
    · by_cases h : A i 0 = 0 <;> simp [reduce,f,g,shorter,h,row_apply]
    · by_cases h : 0 < A i 0 ∧ A j 0 < 0
      · simp only [reduce,f,g,shorter,h,true_and,if_true,row_apply,add_mul,sum_add_distrib,mul_assoc,← mul_sum]
        ring
      · simp [reduce,f,shorter,h,row_apply]
  constructor
  · rintro ⟨z,hz⟩
    let x : Fin n → ℚ := fun j => z j.succ
    have e : (Fin.cons (z 0) x : Fin (n+1) → ℚ) = z := by
      funext i
      cases i using Fin.cases <;> simp [x]
    have ok := (eliminate f (g x)).mp ⟨z 0,fun i => (step x _ i).mp (by rw [e]; exact hz i)⟩
    exact ⟨x,fun r => sub_nonpos.mp (by rw [← eval]; exact ok r)⟩
  · rintro ⟨x,hx⟩
    obtain ⟨t,ht⟩ := (eliminate f (g x)).mpr fun r => by rw [eval]; exact sub_nonpos.mpr (hx r)
    exact ⟨Fin.cons t x,fun i => (step x t i).mpr (ht i)⟩

def check : (d : ℕ) → {T : Type} → [Fintype T] → (T → Fin d → ℚ) → (T → ℚ) → Bool
  | 0, _, _, _, c => decide (∀ i, c i ≤ 0)
  | d+1, _, _, A, c => check d (shorter A) (reduce (fun i => A i 0) c)

theorem check_iff (d : ℕ) {T : Type} [Fintype T] (A : T → Fin d → ℚ) (c : T → ℚ) :
    check d A c = true ↔ Feasible A c := by
  induction d generalizing T with
  | zero =>
    simp only [check,decide_eq_true_eq,Feasible]
    exact ⟨fun h => ⟨0,fun i => by simpa [row_apply] using h i⟩,
      fun ⟨x,h⟩ i => by simpa [row_apply] using h i⟩
  | succ d ih => rw [check,ih,← shorter_iff]

/-- Exclude zero from a rational convex hull without selecting any basis. -/
def misses (v : I → Fin n → ℚ) : Bool :=
  check n (fun i => -v i) (fun _ => 1)

theorem misses_iff (v : I → Fin n → ℚ) :
    misses v = true ↔ ¬ Reachable.InHull v 0 := by
  rw [misses,check_iff,Feasible,Reachable.separate]
  apply exists_congr
  intro a
  apply forall_congr'
  intro i
  have e : row (-v i) a = -row a (v i) := by simp [row_apply,mul_comm]
  rw [e]
  constructor <;> intro h <;> linarith

end SLC.RationalLP
