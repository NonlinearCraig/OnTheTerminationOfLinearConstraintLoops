import SLC.Paper.DualBridge
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.FinCases

/-!
# Deterministic affine thresholds (Theorem 50)

A loop has one linear update with a constant offset, and a finite family
of guard rows. Free initial states are implicit. The row encoding of the
graph, including both inequalities of each equality, connects the
displacement iteration with Proposition 18.
-/

namespace SLC.AffineThreshold

variable {K X I J : Type} [Field K] [AddCommGroup X] [Module K X]

structure Loop (K X I : Type) [Field K] [AddCommGroup X] [Module K X] where
  G : I → X →ₗ[K] K
  b : I → K
  F : X →ₗ[K] X
  u : X

/-- Finite linear coordinates separating the states. The concrete loop
on a column vector uses the individual entries. -/
structure Coordinates (K X J : Type) [Field K] [AddCommGroup X] [Module K X] where
  read : J → X →ₗ[K] K
  eq : ∀ x y : X, (∀ j, read j x = read j y) → x = y

def columns (K J : Type) [Field K] : Coordinates K (J → K) J where
  read j := { toFun := fun x => x j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  eq _ _ := fun h => funext h

def Coordinates.extend (e : Coordinates K X J) : Coordinates K (X × K) (Option J) where
  read
    | none => { toFun := fun x => x.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    | some j => (e.read j).comp
        ({ toFun := fun x => x.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
          (X × K) →ₗ[K] X)
  eq _ _ h := Prod.ext (e.eq _ _ fun j => h (some j)) (h none)

namespace Loop

variable (P : Loop K X I) (e : Coordinates K X J)

def diff : Loop K X I := { P with F := P.F - LinearMap.id }

/-- The update equalities occupy two inequalities per coordinate. -/
def left : I ⊕ (J × Bool) → X →ₗ[K] K
  | .inl i => P.G i
  | .inr (j,false) => -((e.read j).comp P.F)
  | .inr (j,true) => (e.read j).comp P.F

def right (_P : Loop K X I) (e : Coordinates K X J) : I ⊕ (J × Bool) → X →ₗ[K] K
  | .inl _ => 0
  | .inr (j,false) => e.read j
  | .inr (j,true) => -(e.read j)

def rhs : I ⊕ (J × Bool) → K
  | .inl i => P.b i
  | .inr (j,false) => e.read j P.u
  | .inr (j,true) => -(e.read j P.u)

variable [LinearOrder K] [IsStrictOrderedRing K]

def Scaled (s : K) (x y : X) : Prop :=
  (∀ i, s * P.b i ≤ P.G i x) ∧ y = P.F x + s • P.u

def Edge (x y : X) : Prop := P.Scaled 1 x y

def Path (l : ℕ) : Prop := ∃ x : ℕ → X, ∀ t < l, P.Edge (x t) (x (t+1))

def Time (k : ℕ) : Prop := ¬ P.Path (k+1)

def Depth (k : ℕ) : Prop := ∃ a b, Chain.Rank (K := K) P.Edge k a b

/-- A path of length k, with all lengths bounded by k+1. -/
def TimeGap (k : ℕ) : Prop := P.Path k ∧ P.Time (k+1)

/-- Depth is k or k+1, with depth always positive by convention. -/
def DepthGap (k : ℕ) : Prop :=
  P.Depth (k+1) ∧ ∀ j, 1 ≤ j → j < k → ¬ P.Depth j

omit [IsStrictOrderedRing K] in
theorem edge_iff (x y : X) :
    P.Edge x y ↔ (∀ i, P.b i ≤ P.G i x) ∧ y = P.F x + P.u := by
  simp only [Edge,Scaled,one_mul,one_smul]

omit [IsStrictOrderedRing K] in
theorem time_iff (k : ℕ) : P.Time k ↔ ∀ z, ¬ PathFrom P.Edge z (k+1) := by
  constructor
  · rintro no _ ⟨x,_,walk⟩
    exact no ⟨x,walk⟩
  · rintro no ⟨x,walk⟩
    exact no (x 0) ⟨x,rfl,walk⟩

theorem rows (s : K) (x y : X) :
    (∀ i, s * P.rhs e i ≤ P.left e i x + P.right e i y) ↔ P.Scaled s x y := by
  constructor
  · intro h
    refine ⟨fun i => ?_,e.eq _ _ fun j => ?_⟩
    · simpa only [left,right,rhs,LinearMap.zero_apply,add_zero] using h (.inl i)
    · have lo := h (.inr (j,false))
      have hi := h (.inr (j,true))
      simp only [left,right,rhs,LinearMap.neg_apply,LinearMap.comp_apply,mul_neg] at lo hi
      rw [map_add,map_smul,smul_eq_mul]
      linarith only [lo,hi]
  · rintro ⟨g,rfl⟩ (i|⟨j,_|_⟩)
    · simpa only [left,right,rhs,LinearMap.zero_apply,add_zero] using g i
    · simp only [left,right,rhs,LinearMap.neg_apply,LinearMap.comp_apply,map_add,map_smul,
        smul_eq_mul]
      linarith
    · simp only [left,right,rhs,LinearMap.neg_apply,LinearMap.comp_apply,map_add,map_smul,
        smul_eq_mul,mul_neg]
      linarith

theorem graph : Chain.Edge (P.left e) (P.right e) (P.rhs e) = P.Edge := by
  funext x y
  apply propext
  simpa only [Chain.Edge, Edge, one_mul] using P.rows e 1 x y

theorem block (s : K) (x y : X) :
    (∀ i, s * P.rhs e i ≤ P.left e i x + P.right e i x + P.right e i y) ↔
      P.diff.Scaled s x y := by
  simp only [add_assoc,← map_add]
  rw [P.rows e]
  simp only [Scaled,diff,LinearMap.sub_apply,LinearMap.id_apply]
  apply and_congr_right
  intro _
  rw [sub_add_eq_add_sub]
  exact (eq_sub_iff_add_eq.trans (by rw [add_comm y x])).symm

/-- The displacement chain reads the constant term only at time zero.
Writing the impulse as 0^j lets the clock store it by the update a' = 0. -/
theorem displacement_iff (k : ℕ) :
    Chain.Displacements (P.left e) (P.right e) (P.rhs e) k ↔
    ∃ x : ℕ → X, ∀ t ≤ k, P.diff.Scaled (0^t) (x t) (x (t+1)) := by
  constructor
  · rintro ⟨z,y,first,later⟩
    refine ⟨fun t => Nat.casesOn t z y,?_⟩
    rintro (_|t) ht
    · rw [← P.block e]
      change ∀ i, 0^0 * P.rhs e i ≤ P.left e i z + P.right e i z + P.right e i (y 0)
      simpa only [pow_zero,one_mul] using first
    · rw [← P.block e]
      change ∀ i, 0^(t+1) * P.rhs e i ≤ P.left e i (y t) + P.right e i (y t) + P.right e i (y (t+1))
      simpa only [pow_succ,mul_zero,zero_mul] using later t ht
  · rintro ⟨x,h⟩
    refine ⟨x 0,fun j => x (j+1),?_,?_⟩
    · simpa only [pow_zero,one_mul] using (P.block e _ _ _).mpr (h 0 (Nat.zero_le _))
    · intro t ht
      simpa only [pow_succ,mul_zero,zero_mul] using (P.block e _ _ _).mpr (h (t+1) ht)

include e in
theorem depth_iff [Fintype I] [Fintype J] {k : ℕ} (hk : 1 ≤ k) :
    P.Depth k ↔ ¬ ∃ x : ℕ → X, ∀ t ≤ k, P.diff.Scaled (0^t) (x t) (x (t+1)) := by
  rw [Depth,← P.graph e,Dual.rank_iff_no_chain _ _ _ hk,P.displacement_iff e]

end Loop
end SLC.AffineThreshold
