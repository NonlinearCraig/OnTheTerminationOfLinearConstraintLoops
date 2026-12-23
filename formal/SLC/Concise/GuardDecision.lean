import SLC.Concise.GuardTable
import SLC.Branching.Test

/-! # A finite decision procedure for the polynomial case of Theorem 65

The machine tests the one-successor property on the input inequalities,
recovers an integral reference matrix and checks the annihilating identity
on basis vectors. The only external promise is existence of a bounded
deviation matrix. Outside the checked subclass the procedure can abstain.
No resource bound on this executable search is asserted.
-/

namespace SLC.Concise.GuardOrbit
open Labels Branching.Successors

variable {n r p m : ℕ} (P : Rows n r) (M : Vec n →+ Vec n)

def identityTest (p m : ℕ) :=
  decide (∀ i : Fin n, ((T M^p-1)^m * T M^m) (Rows.unitVec i) = 0)

theorem identity_iff : identityTest M p m = true ↔ Poly M p m := by
  rw [identityTest,decide_eq_true_eq]
  unfold Poly
  constructor
  · intro h
    apply LinearMap.ext
    intro z
    have e : (∑ j, z j • Rows.unitVec j) = z := by
      funext i
      simp [Finset.sum_apply,Rows.unitVec,mul_ite]
    rw [← e,map_sum]
    simp only [map_smul,h,smul_zero,Finset.sum_const_zero,LinearMap.zero_apply]
  · intro h i
    rw [h,LinearMap.zero_apply]

def infinite (p m : ℕ) : Bool :=
  (tuples (boxWidth P) r n).any fun a =>
    (List.range (volume n r (2^boxWidth P) + 1)).any fun s =>
      Labels.check (2^boxWidth P) (data P) a s &&
        test P (chosen P) (offset (data P) a) s (p*s) m

theorem infinite_iff (hf : Functional P) (bd : ∃ N, RealDeviation P N)
    (hp : 0 < p) (h : Poly (chosen P) p m) :
    infinite P p m = true ↔ Nontermination P.Step := by
  rw [periodic_from_input P hf bd]
  simp only [infinite,List.any_eq_true,List.mem_range,Bool.and_eq_true]
  constructor
  · rintro ⟨a,_,s,_,ok,pass⟩
    have pos := ((Labels.check_iff _ _ _ _).mp ok).2.1
    exact ⟨a,s,ok,(correct P _ _ pos hp h).mp pass⟩
  · rintro ⟨a,s,ok,pass⟩
    obtain ⟨inside,pos,le,_⟩ := (Labels.check_iff _ _ _ _).mp ok
    exact ⟨a,in_tuples a (fun j i => small_iff.mpr (inside j i)),s,
      Nat.lt_succ_of_le le,ok,(correct P _ _ pos hp h).mpr pass⟩

/-- A positive answer means termination from every integer start. -/
def terminates (p m : ℕ) : Option Bool :=
  if Branching.Successors.check P 2 = false ∧ 0 < p ∧ identityTest (chosen P) p m = true
  then some (!infinite P p m) else none

theorem accepts (p m : ℕ) : (terminates P p m).isSome = true ↔
    Functional P ∧ 0 < p ∧ Poly (chosen P) p m := by
  simp only [terminates,← functional,← identity_iff]
  split <;> simp_all

theorem correct_answer (bd : ∃ N, RealDeviation P N) {answer : Bool}
    (ok : terminates P p m = some answer) :
    (answer = true ↔ ¬Nontermination P.Step) := by
  unfold terminates at ok
  split at ok
  · rename_i a
    have h := infinite_iff P ((functional P).mp a.1) bd a.2.1
      ((identity_iff _).mp a.2.2)
    obtain rfl := Option.some.inj ok
    simp [← h]
  · contradiction

end SLC.Concise.GuardOrbit
