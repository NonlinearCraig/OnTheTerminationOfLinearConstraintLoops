import SLC.Paper.IntegerHullWidth
import SLC.Paper.BoundedGraphIsolation

/-!
# Explicit coordinate bounds for bounded input polyhedra

The recession directions in a rational ray expansion vanish whenever
the system is bounded over an ordered field. Each remaining term has
positive integral scale, so the total coordinate bound needs no factor
depending on the number of rows.
-/

namespace SLC.BoundedGraph

open Finset IntegerHull
variable {d r H b : ℕ} {P : Rows d r} {K : Type}
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem scaled_bound {J : Type} [Fintype J] {B : ℕ}
    (s : J → ℕ) (w : J → ℚ) (nn : ∀ j, 0 ≤ w j)
    (mass : ∑ j, w j * s j = 1) (u : J → ℤ)
    (small : ∀ j, (u j).natAbs ≤ B) (zero : ∀ j, s j = 0 → u j = 0)
    (z : ℚ) (sum : ∑ j, w j * u j = z) : |z| ≤ (B:ℚ) := by
  calc
    |z| ≤ ∑ j, |w j * (u j:ℚ)| := by rw [← sum]; exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, w j * (s j:ℚ) * (B:ℚ) := by
      apply sum_le_sum
      intro j _
      by_cases eq : s j = 0
      · simp [eq,zero j eq]
      rw [abs_mul,abs_of_nonneg (nn j),mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (nn j)
      have pos : (1:ℚ) ≤ s j := by exact_mod_cast (show 1 ≤ s j by omega)
      have sz : |(u j:ℚ)| ≤ (B:ℚ) := by
        have := small j
        exact_mod_cast (show |u j| ≤ (B:ℤ) from abs_le.mpr (by omega))
      exact sz.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) pos)
    _ = _ := by rw [← sum_mul,mass,one_mul]

theorem rational_box (finite : Isolation.Bounded K P) (pos : 1 ≤ H) (h : Box.Height P H)
    {x y : QVec d} (e : Isolation.FE P x y) (i : Fin d) :
    |x i| ≤ (Box.bound d H:ℚ) ∧ |y i| ≤ (Box.bound d H:ℚ) := by
  have field : Isolation.FE P (fun j => (x j:K)) (fun j => (y j:K)) := by
    rw [Isolation.matrix_iff] at e ⊢
    intro k
    simpa only [Rat.cast_add,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast]
      using (Rat.cast_le (K := K)).mpr (e k)
  obtain ⟨J,inst,v,s,w,_,ok,nn,mass,sum⟩ :=
    Box.decompose P pos h (z := (x,y)) e
  have zero (j : J) (hj : s j = 0) : (v j).1 = 0 ∧ (v j).2 = 0 := by
    apply Isolation.integer_recession P field finite
    intro k
    have eq := (ok j).2.2 k
    rw [hj,Nat.cast_zero,zero_mul,form_lift] at eq
    exact_mod_cast eq
  constructor
  · apply scaled_bound s w nn mass (fun j => (v j).1 i) (fun j => (ok j).2.1.1 i)
      (fun j hj => congrFun (zero j hj).1 i)
    have p := congrFun (congrArg Prod.fst sum) i
    simp only [Prod.fst_sum,Prod.smul_fst,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,liftPair,castVec] at p
    exact p
  · apply scaled_bound s w nn mass (fun j => (v j).2 i) (fun j => (ok j).2.1.2 i)
      (fun j hj => congrFun (zero j hj).2 i)
    have p := congrFun (congrArg Prod.snd sum) i
    simp only [Prod.snd_sum,Prod.smul_snd,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,liftPair,castVec] at p
    exact p

/-- Integer box obtained directly from the dimension and coefficient height. -/
theorem input_box (finite : Isolation.Bounded K P) (pos : 1 ≤ H) (h : Box.Height P H) :
    Boxed P (Box.bound d H) := by
  intro x y e
  have ab := rational_box finite pos h (extend_edge (K := ℚ) e)
  exact ⟨fun i => by exact_mod_cast (ab i).1,fun i => by exact_mod_cast (ab i).2⟩

end SLC.BoundedGraph
