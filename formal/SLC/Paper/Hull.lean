import SLC.Paper.Farkas
import SLC.Paper.Chain
import Mathlib.Algebra.BigOperators.Pi

/-!
# The finite displacement test in Proposition 63

A relation may contain infinitely many edges. We require a finite list of
actual displacements whose convex hull contains the rest. A separate lower
bound for each linear form on the sources permits an affine shift. Both
requirements are automatic for an explicitly listed finite relation.
-/

namespace SLC.Reachable
open Chain Finset

variable {n : ℕ} {I K : Type} [Fintype I]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A convex combination over the state field, including the empty list. -/
def InHull (v : I → Fin n → K) (z : Fin n → K) : Prop :=
  ∃ w : I → K, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = z

theorem InHull.decreases {v : I → Fin n → K} {z : Fin n → K}
    (h : InHull v z) (a : (Fin n → K) →ₗ[K] K)
    (le : ∀ i, a (v i) ≤ -1) : a z ≤ -1 := by
  obtain ⟨w,hw,sum,rfl⟩ := h
  rw [map_sum]
  calc
    _ ≤ ∑ i, w i * (-1) := by
      apply sum_le_sum
      intro i _
      rw [map_smul,smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (le i) (hw i)
    _ = -1 := by rw [← sum_mul,sum,one_mul]

theorem separate (v : I → Fin n → K) :
    (¬ InHull v 0) ↔ ∃ a : Fin n → K, ∀ i, row a (v i) ≤ -1 := by
  classical
  constructor
  · intro no
    by_cases h : ∃ a, ∀ i, 1 ≤ row (-v i) a
    · obtain ⟨a,p⟩ := h
      refine ⟨a,fun i => ?_⟩
      have e : row (-v i) a = -row a (v i) := by
        simp [row_apply, mul_comm]
      rw [← neg_le_neg_iff,neg_neg,← e]
      exact p i
    obtain ⟨w,hw,ann,pos⟩ := (SLC.Paper.farkas (fun i => row (-v i)) (fun _ => 1)).mp h
    simp only [mul_one] at pos
    refine False.elim (no ⟨fun i => (∑ j, w j)⁻¹ * w i,
      fun i => mul_nonneg (inv_nonneg.mpr pos.le) (hw i),?_,?_⟩)
    · rw [← mul_sum,inv_mul_cancel₀ pos.ne']
    · funext j
      have e := ann (fun k => if j = k then 1 else 0)
      simp [row_apply,mul_ite] at e
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,mul_assoc,← mul_sum,e,mul_zero]
  · rintro ⟨a,ha⟩ h
    have u := h.decreases (row a) ha
    rw [map_zero] at u
    exact (neg_lt_zero.mpr zero_lt_one).not_ge u

variable {R : (Fin n → K) → (Fin n → K) → Prop}

def Ranked (R : (Fin n → K) → (Fin n → K) → Prop) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ ∃ a b, Rank (K := K) R d a b

/-- The vertices are displacements of actual edges, not limits added by closure. -/
theorem hull_test (x y : I → Fin n → K) (realized : ∀ i, R (x i) (y i))
    (cover : ∀ p q, R p q → InHull (fun i => y i - x i) (q - p))
    (shift : ∀ a : Fin n → K, ∃ b, ∀ p q, R p q → 0 ≤ row a p + b) :
    (Ranked R ↔ ¬ InHull (fun i => y i - x i) 0) ∧
    (Ranked R ↔ ∃ a b, Rank (K := K) R 1 (fun _ => row a) (fun _ => b)) := by
  have left : Ranked R → ¬ InHull (fun i => y i - x i) 0 := by
    rintro ⟨d,_,a,b,h⟩ hull
    have u := hull.decreases (a 0) (fun i => by
      obtain ⟨j,_,_,_,drop⟩ := h _ _ (realized i)
      rw [map_sub]
      linarith only [drop 0 (Nat.zero_le j)])
    rw [map_zero] at u
    exact (neg_lt_zero.mpr zero_lt_one).not_ge u
  have right (no : ¬ InHull (fun i => y i - x i) 0) :
      ∃ a b, Rank (K := K) R 1 (fun _ => row a) (fun _ => b) := by
    obtain ⟨a,ha⟩ := (separate _).mp no
    obtain ⟨b,hb⟩ := shift a
    refine ⟨a,b,fun p q e => ⟨0,by decide,hb _ _ e,fun j hj => by omega,fun _ _ => ?_⟩⟩
    have u := (cover _ _ e).decreases (row a) ha
    rw [map_sub] at u
    linarith only [u]
  have one : (∃ a b, Rank (K := K) R 1 (fun _ => row a) (fun _ => b)) → Ranked R := by
    rintro ⟨a,b,h⟩
    exact ⟨1,le_rfl,_,_,h⟩
  exact ⟨⟨left,one ∘ right⟩,⟨right ∘ left,one⟩⟩

def listed (x y : I → Fin n → K) (p q : Fin n → K) : Prop :=
  ∃ i, x i = p ∧ y i = q

/-- A finite edge table needs no hypotheses about source bounds or polytopes. -/
theorem finite_test (x y : I → Fin n → K) :
    (Ranked (listed x y) ↔ ¬ InHull (fun i => y i - x i) 0) ∧
    (Ranked (listed x y) ↔ ∃ a b, Rank (K := K) (listed x y) 1
      (fun _ => row a) (fun _ => b)) := by
  classical
  apply hull_test x y (fun i => ⟨i,rfl,rfl⟩)
  · rintro _ _ ⟨i,rfl,rfl⟩
    refine ⟨fun j => if i = j then 1 else 0,fun j => ?_,?_,?_⟩
    · by_cases e : i = j <;> simp [e]
    · simp
    · simp [ite_smul]
  · intro a
    refine ⟨∑ i, |row a (x i)|,?_⟩
    rintro _ _ ⟨i,rfl,rfl⟩
    have u : -row a (x i) ≤ ∑ j, |row a (x j)| :=
      (neg_le_abs _).trans (single_le_sum (fun j _ => abs_nonneg (row a (x j))) (mem_univ i))
    linarith only [u]

end SLC.Reachable
