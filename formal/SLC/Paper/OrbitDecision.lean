import SLC.Paper.RationalLP
import SLC.Paper.OrbitGuard
import Mathlib.Data.Nat.Find

/-!
# A single Positivity query followed by finite rational elimination

The oracle supplies just a Boolean. If it returns false, search the actual
orbit for the first failed guard. The proof of termination of this search
uses only the oracle specification, never a bound on the first failure.
-/

namespace SLC.SingleOrbit
open AffineThreshold Reachable Markov

structure Oracle (n : ℕ) where
  ask : Query n → Bool
  correct : ∀ q, ask q = true ↔ q.Positive

variable {m n : ℕ} (P : Loop ℚ (Fin n → ℚ) (Fin m)) (x : Fin n → ℚ)

instance passDecidable (j : ℕ) : Decidable (pass P x j) := by
  unfold pass
  infer_instance

def delta (J : ℕ) (i : Fin J) : Fin n → ℚ :=
  iter P x (i.val + 1) - iter P x i.val

theorem finite_case {J : ℕ} (before : ∀ i < J, pass P x i) (bad : ¬pass P x J) :
    (RationalLP.misses (delta P x J) = true ↔ Ranked (reached P x)) ∧
      (Ranked (reached P x) ↔ ∃ a b,
        Chain.Rank (reached P x) 1 (fun _ => Chain.row a) (fun _ => b)) := by
  have eq := funext (fun p => funext (fun q => propext (failure_table P x before bad p q)))
  rw [RationalLP.misses_iff,eq]
  obtain ⟨a,b⟩ := finite_test (fun i : Fin J => iter P x i.val) (fun i => iter P x (i.val+1))
  exact ⟨a.symm,b⟩

theorem impossible (h : (query P x).Positive) : ¬ Ranked (reached P x) := by
  rintro ⟨_,_,_,_,r⟩
  exact r.terminates ((infinite_iff P x).mpr h)

variable (O : Oracle ((m+1)*(n+1)))

theorem fail_of_no (h : ¬ O.ask (query P x) = true) : ∃ j, ¬pass P x j :=
  not_forall.mp (fun u => h ((O.correct _).mpr ((positive_iff _ _).mpr u)))

def solve : Bool :=
  if h : O.ask (query P x) = true then false
  else RationalLP.misses (delta P x (Nat.find (fail_of_no P x O h)))

theorem solve_iff : solve P x O = true ↔ Ranked (reached P x) := by
  unfold solve
  split
  · rename_i h
    exact iff_of_false (by decide) (impossible _ _ ((O.correct _).mp h))
  · rename_i h
    have bad := fail_of_no P x O h
    exact (finite_case P x (fun _ i => not_not.mp (Nat.find_min bad i))
      (Nat.find_spec bad)).1

theorem one_iff :
    Ranked (reached P x) ↔ ∃ a b,
      Chain.Rank (reached P x) 1 (fun _ => Chain.row a) (fun _ => b) := by
  by_cases h : (query P x).Positive
  · exact ⟨fun r => (impossible P x h r).elim,fun ⟨a,b,r⟩ => ⟨1,le_rfl,_,_,r⟩⟩
  · have bad := not_forall.mp (fun z => h ((positive_iff _ _).mpr z))
    exact (finite_case P x (fun _ i => not_not.mp (Nat.find_min bad i))
      (Nat.find_spec bad)).2

theorem forward64 :
    (solve P x O = true ↔ Ranked (reached P x)) ∧
    (solve P x O = true ↔ ∃ a b,
      Chain.Rank (reached P x) 1 (fun _ => Chain.row a) (fun _ => b)) :=
  ⟨solve_iff _ _ _,(solve_iff _ _ _).trans (one_iff _ _)⟩

end SLC.SingleOrbit
