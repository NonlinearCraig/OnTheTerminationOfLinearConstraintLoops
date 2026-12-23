import SLC.Paper.Layers
import SLC.Paper.Faces
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-!
# Finite horizons for polyhedral loops with a prescribed initial set

The relation at time t uses exactly t+1 edges. Only the first point
satisfies the initial constraints. The linear programs have finitely many
rows even though a witness is represented by an infinite sequence.
-/

namespace SLC.Reachable
open Chain Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {n : ℕ} {I J : Type}

abbrev State (n : ℕ) (K : Type) := Fin n → K

structure System (n : ℕ) (I J K : Type) where
  A : I → State n K
  B : I → State n K
  c : I → K
  G : J → State n K
  h : J → K

/-- This formulation of boundedness avoids a choice of norm. -/
def Box (S : Set (State n K)) : Prop :=
  ∀ i, ∃ b : K, ∀ x ∈ S, |x i| ≤ b

theorem Box.bound {S : Set (State n K)} (h : Box S)
    (a : State n K →ₗ[K] K) : ∃ b : K, ∀ x ∈ S, a x ≤ b := by
  classical
  choose B up using h
  let e (i : Fin n) : State n K := fun j => if i = j then 1 else 0
  refine ⟨∑ i, B i * |a (e i)|, fun x hx => ?_⟩
  have expand : x = ∑ i, x i • e i := by
    funext j
    simp [sum_apply,e,mul_ite]
  rw [expand,map_sum]
  apply sum_le_sum
  intro i _
  rw [map_smul,smul_eq_mul]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (up i x hx) (abs_nonneg _)

namespace System
variable (P : System n I J K)

def start : Set (State n K) := {x | ∀ i, P.h i ≤ row (P.G i) x}
def step := Edge (fun i => row (P.A i)) (fun i => row (P.B i)) P.c
def reach := edges P.step P.start

def LocalBounds : Prop :=
  Box P.start ∧ ∀ S, Box S → Box {y | ∃ x ∈ S, P.step x y}

omit [IsStrictOrderedRing K] in
theorem layers (h : P.LocalBounds) (t : ℕ) : Box (layer P.step P.start t) := by
  induction t with
  | zero => exact h.1
  | succ t ih => exact h.2 _ ih

abbrev Index (I J : Type) (t : ℕ) := J ⊕ (Fin (t+1) × I)

def read (t : ℕ) (a : State n K) : (ℕ → State n K) →ₗ[K] K where
  toFun u := row a (u t)
  map_add' x y := by simp only [Pi.add_apply,map_add]
  map_smul' c x := by simp only [Pi.smul_apply,map_smul,RingHom.id_apply]

def rows (t : ℕ) : Index I J t → (ℕ → State n K) →ₗ[K] K :=
  Sum.elim (fun i => read 0 (P.G i)) fun e =>
    read e.1.val (P.A e.2) + read (e.1.val+1) (P.B e.2)

def rhs (t : ℕ) : Index I J t → K := Sum.elim P.h fun e => P.c e.2
def prefixAt (t : ℕ) := Faces.Feasible (P.rows t) (P.rhs t)

omit [IsStrictOrderedRing K] in
theorem prefix_iff (t : ℕ) (u : ℕ → State n K) :
    P.prefixAt t u ↔ u 0 ∈ P.start ∧ ∀ j < t+1, P.step (u j) (u (j+1)) := by
  constructor
  · exact fun h => ⟨fun i => h (.inl i),fun j hj i => h (.inr (⟨j,hj⟩,i))⟩
  · rintro ⟨init,run⟩ (i|⟨j,i⟩)
    · exact init i
    · exact run j.val j.isLt i

omit [IsStrictOrderedRing K] in
theorem at_layer {t j : ℕ} {u} (h : P.prefixAt t u) (le : j ≤ t+1) :
    u j ∈ layer P.step P.start j := by
  obtain ⟨init,run⟩ := (P.prefix_iff t u).mp h
  exact (layer_iff _ _ _ _).mpr ⟨u,init,fun i hi => run i (hi.trans_le le),rfl⟩

omit [IsStrictOrderedRing K] in
theorem reach_iff (x y : State n K) :
    P.reach x y ↔ ∃ t u, P.prefixAt t u ∧ u t = x ∧ u (t+1) = y := by
  constructor
  · rintro ⟨⟨t,h⟩,e⟩
    obtain ⟨u,init,run,rfl⟩ := (layer_iff _ _ _ _).mp h
    let v := fun i => if i ≤ t then u i else y
    refine ⟨t,v,(P.prefix_iff _ _).mpr ⟨by simpa [v] using init,?_⟩,by simp [v],by simp [v]⟩
    intro i hi
    by_cases lt : i < t
    · simp only [v,if_pos lt.le,if_pos (Nat.succ_le_of_lt lt)]
      exact run _ lt
    · have eq : i = t := by omega
      subst i
      simpa [v] using e
  · rintro ⟨t,u,h,rfl,rfl⟩
    exact ⟨⟨t,P.at_layer h (by omega)⟩,((P.prefix_iff _ _).mp h).2 t (by omega)⟩

theorem bounded_of_rank [Archimedean K] (h : P.LocalBounds) (r : Ranked P.reach) :
    boundedTime P.step P.start := by
  obtain ⟨d,_,a,b,r⟩ := r
  apply uniform_bound _ _ (d := d) (fun j x => a j x + b j)
  · intro j _ t
    obtain ⟨B,hB⟩ := (P.layers h t).bound (a j)
    exact ⟨B+b j, fun x hx => add_le_add_left (hB x hx) _⟩
  · intro x y e
    obtain ⟨i,hi,on,_,drop⟩ := r _ _ e
    exact ⟨i,hi,on,fun j hj => by simpa only [add_sub_add_right_eq_sub] using drop j hj⟩

end System
end SLC.Reachable
