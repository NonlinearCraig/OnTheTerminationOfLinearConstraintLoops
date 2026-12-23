import SLC.Paper.IntegerHullTimeRows

/-!
# Evaluating the polynomial trajectory on the integer lattice

Initially level zero meets the fixed right side and every later level
meets the homogeneous rows. Add each next level into its predecessor.
Level zero then follows an infinite integer path. This is the Pascal
recursion, so no factorial denominators are introduced.
-/

namespace SLC.IntegerHull.Runtime

variable {I : Type} {n H : ℕ}

def grow (z : ℕ → Vec n) : ℕ → ℕ → Vec n
  | 0 => z
  | t+1 => fun j => grow z t j + grow z t (j+1)

def letter (A B : I → QVec n →ₗ[ℚ] ℚ) (z : ℕ → Vec n) (j : ℕ) (i : I) :=
  (A+B) i (castVec (z j)) + B i (castVec (z (j+1)))

theorem cast_add (x y : Vec n) : castVec (x+y) = castVec x + castVec y := by
  ext
  simp [castVec]

theorem evolve (A B : I → QVec n →ₗ[ℚ] ℚ) (z : ℕ → Vec n) (t j : ℕ) (i : I) :
    letter A B (grow z (t+1)) j i =
      letter A B (grow z t) j i + letter A B (grow z t) (j+1) i := by
  simp only [letter,grow,cast_add,map_add]
  ring

theorem iterate (A B : I → QVec n →ₗ[ℚ] ℚ) (c : I → ℚ) (z : ℕ → Vec n)
    (init : ∀ j i, (if j = 0 then c i else 0) ≤ letter A B z j i) :
    ∀ t i, c i ≤ A i (castVec (grow z t 0)) + B i (castVec (grow z (t+1) 0)) := by
  have keep (t j : ℕ) (i : I) :
      (if j = 0 then c i else 0) ≤ letter A B (grow z t) j i := by
    induction t generalizing j with
    | zero => exact init j i
    | succ t ih =>
      rw [evolve]
      exact (ih j).trans (le_add_of_nonneg_right (by simpa using ih (j+1)))
  intro t i
  simpa [grow,letter,cast_add,add_assoc] using keep t 0 i

variable [Fintype I]

theorem integral_run (A B : I → Vec n) (c : I → ℤ) (pos : 1 ≤ H)
    (ha : ∀ i j, (A i j).natAbs ≤ H) (hb : ∀ i j, (B i j).natAbs ≤ H)
    (hc : ∀ i, (c i).natAbs ≤ H) {U : ℚ}
    (long : Long (rows A) (rows B) (fun i => (c i:ℚ)) U) :
    ∃ q : ℕ, 0 < q ∧ q ≤ Box.radius (columns n (Fintype.card I)) (2*H) ∧
      ∃ x : ℕ → Vec n, ∀ t i, (q:ℚ) * c i ≤
        rows A i (castVec (x t)) + rows B i (castVec (x (t+1))) := by
  obtain ⟨q,hq,small,u,hu⟩ := integer_program A B c pos ha hb hc long
  let s := Fintype.card I
  let z (j : ℕ) := if j ≤ s then u j else 0
  refine ⟨q,hq,small,fun t => grow z t 0,iterate (rows A) (rows B)
    (fun i => (q:ℚ) * c i) z ?_⟩
  intro j i
  have zero : castVec (0:Vec n) = 0 := by ext; simp [castVec]
  by_cases le : j ≤ s
  · have p := hu (⟨j,Nat.lt_succ_of_le le⟩,i,true)
    change (q:ℚ) * (if j = 0 then (c i:ℚ) else 0) ≤
      1 * ((rows A + rows B) i (castVec (u j)) +
        if j < s then rows B i (castVec (u (j+1))) else 0) at p
    rw [one_mul,mul_ite,mul_zero] at p
    unfold letter
    by_cases lt : j < s
    · simpa only [z,if_pos le,if_pos lt,if_pos (show j+1 ≤ s from lt)] using p
    · simpa only [z,if_pos le,if_neg lt,if_neg (show ¬ j+1 ≤ s from lt),zero,map_zero] using p
  · have ne : j ≠ 0 := by omega
    simp [ne,letter,z,le,show ¬ j+1 ≤ s by omega,zero]

end SLC.IntegerHull.Runtime
