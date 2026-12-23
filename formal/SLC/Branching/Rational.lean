import SLC.Branching.Short
import Mathlib.Tactic.FieldSimp

/-!
# Lemma 66 with a rational input matrix

A signed numerator and a positive denominator are supplied separately
for every entry. The common bound b may be taken to be the maximum
length of a whole row. No denominator is shared across different rows.
-/

namespace SLC.Branching.Short
open Finset

variable {d b : ℕ} {I : Type}

def Feasible (A : I → Fin d → ℚ) (c : I → ℚ) (x : Vec d) :=
  ∀ i, c i ≤ ∑ j, A i j * (x j : ℚ)

def width (d b : ℕ) := bits d (b + b*(d+1))

def Small (b : ℕ) (x : ℚ) :=
  ∃ (u : ℤ) (v : ℕ), u.natAbs ≤ 2^b ∧ 0 < v ∧ v ≤ 2^b ∧ x = u / (v : ℚ)

theorem clear_form (f : Option (Fin d) → ℚ) (h : ∀ j, Small b (f j)) :
    ∃ (r : ℚ) (a : Option (Fin d) → ℤ), 0 < r ∧
      (∀ j, (a j).natAbs ≤ 2^(b + b*(d+1))) ∧ ∀ j, (a j : ℚ) = r*f j := by
  choose u v hu hv vh eq using h
  let S := (univ : Finset (Option (Fin d)))
  let r := ∏ j ∈ S, v j
  let m (k) := ∏ j ∈ S.erase k, v j
  have rp : 0 < r := prod_pos fun i _ => hv i
  have top : r ≤ 2^(b*(d+1)) := by
    have le : r ≤ ∏ _ ∈ S, 2^b := prod_le_prod' (fun i _ => vh i)
    simpa [S,pow_mul] using le
  have key (k) : v k * m k = r := mul_prod_erase _ _ (mem_univ k)
  refine ⟨r,fun j => u j * (m j : ℤ),by exact_mod_cast rp,fun j => ?_,fun j => ?_⟩
  · have mm : m j ≤ r := (Nat.le_mul_of_pos_left _ (hv j)).trans_eq (key j)
    rw [Int.natAbs_mul,Int.natAbs_natCast,pow_add]
    exact Nat.mul_le_mul (hu j) (mm.trans top)
  · have nz : (v j : ℚ) ≠ 0 := by exact_mod_cast (hv j).ne'
    rw [eq j,← key j]
    push_cast
    field_simp

/-- One sign and at most width d b magnitude bits per coordinate.
Neither the width nor the total d * (width d b + 1) mentions card I. -/
theorem lemma66 [Fintype I] (A : I → Fin d → ℚ) (c : I → ℚ)
    (ha : ∀ i j, Small b (A i j)) (hc : ∀ i, Small b (c i))
    (sat : ∃ x, Feasible A c x) :
    ∃ x, Feasible A c x ∧ ∀ j, (x j).natAbs < 2^width d b := by
  let f (i : I) : Option (Fin d) → ℚ := fun k => k.elim (c i) (A i)
  have h (i k) : Small b (f i k) := by
    cases k with
    | none => exact hc i
    | some j => exact ha i j
  choose r a pos bound eq using fun i => clear_form (f i) (h i)
  let U (i : I) (j : Fin d) := a i (some j)
  let V (i : I) := a i none
  have same (x : Vec d) : Good U V x ↔ Feasible A c x := by
    apply forall_congr'
    intro i
    have base : (V i : ℚ) = r i * c i := eq i none
    have val (j) : (U i j : ℚ) = r i * A i j := eq i (some j)
    rw [← Int.cast_le (R := ℚ), base, Int.cast_sum]
    simp only [Int.cast_mul,val,mul_assoc,← mul_sum]
    exact mul_le_mul_iff_right₀ (pos i)
  obtain ⟨x,ok⟩ := sat
  obtain ⟨y,hy,fit⟩ := integer U V (fun i j => bound i (some j))
    (fun i => bound i none) ⟨x,(same x).mpr ok⟩
  exact ⟨y,(same y).mp hy,fit⟩

end SLC.Branching.Short
