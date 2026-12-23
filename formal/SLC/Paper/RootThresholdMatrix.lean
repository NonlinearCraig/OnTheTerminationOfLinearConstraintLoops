import SLC.Paper.RootThresholdRun
import Mathlib.LinearAlgebra.Pi

/-!
# Bounded guards and nonnegative updates

The raw coordinates are ordered by two clock registers and five cells
for each radicand. The displayed entry theorem concerns the whole
runtime matrix in those coordinates.
-/

namespace SLC.RootThreshold
open AffineThreshold

noncomputable section
variable {m : ℕ} (K : Type) [Field K]

def raw (m : ℕ) : State K m ≃ₗ[K] (Coord m → K) where
  toFun x j := (coord K m).read j x
  invFun y := (fun i => y (.inr (i,0)),fun i => (y (.inr (i,1)),y (.inr (i,2))),
    fun i => (y (.inr (i,3)),y (.inr (i,4))),y (.inl false),y (.inl true))
  left_inv _ := rfl
  right_inv y := by
    funext j
    rcases j with (_|_)|⟨i,j⟩
    · rfl
    · rfl
    · fin_cases j <;> rfl
  map_add' x y := funext fun j => map_add ((coord K m).read j) x y
  map_smul' a x := funext fun j => map_smul ((coord K m).read j) a x

namespace Input
variable (P : Input m) [LinearOrder K] [IsStrictOrderedRing K]

theorem bounded (strict : Bool) (x : State K m)
    (hx : ∀ i, (P.runtime K strict).b i ≤ (P.runtime K strict).G i x) (j : Coord m) :
    0 ≤ raw K m x j ∧ raw K m x j ≤ max (P.b : K) P.k := by
  have d := (P.guards K strict x).mp hx
  rcases j with (_|_)|⟨i,l⟩
  · have le : (1 : K) ≤ P.b := by exact_mod_cast P.b_pos
    exact ⟨d.dLo,d.dHi.trans (le.trans (le_max_left _ _))⟩
  · exact ⟨d.tLo,d.tHi.trans (le_max_right _ _)⟩
  · exact ⟨(d.data i l).1,(d.data i l).2.trans (le_max_left _ _)⟩

theorem positive_map (strict : Bool) (x : State K m) (hx : ∀ j, 0 ≤ raw K m x j)
    (j : Coord m) : 0 ≤ raw K m ((P.runtime K strict).F x) j := by
  have act (i : Fin m) (v : K × K) (p : 0 ≤ v.1) (q : 0 ≤ v.2) :
      0 ≤ (pell (P.a i : K) P.b v).1 ∧ 0 ≤ (pell (P.a i : K) P.b v).2 := by
    change 0 ≤ ((P.b : K)*v.1 + P.a i*v.2)/(P.b + P.a i : K) ∧
      0 ≤ (v.1 + P.b*v.2)/(P.b + P.a i : K)
    constructor <;> positivity
  rcases j with (_|_)|⟨i,l⟩
  · exact mul_nonneg (by norm_num : 0 ≤ (2 : K)⁻¹) (hx (.inl false))
  · exact hx (.inl true)
  · have y := act i (x.2.1 i) (hx (.inr (i,1))) (hx (.inr (i,2)))
    have w := act i (x.2.2.1 i) (hx (.inr (i,3))) (hx (.inr (i,4)))
    fin_cases l
    · exact hx (.inr (i,0))
    · exact y.1
    · exact y.2
    · exact w.1
    · exact w.2

theorem nonnegative (strict : Bool) (i j : Coord m) :
    0 ≤ raw K m ((P.runtime K strict).F ((raw K m).symm (Pi.single j 1))) i := by
  apply P.positive_map K strict
  intro l
  rw [LinearEquiv.apply_symm_apply]
  simp only [Pi.single_apply]
  split <;> simp

theorem dimensions :
    Fintype.card (Coord m) = 2+m*5 ∧ Fintype.card (Row m) = 6+m*20 := by
  simp [Coord,Row,Local]

end Input
end
end SLC.RootThreshold
