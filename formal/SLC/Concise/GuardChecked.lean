import SLC.Concise.GuardDecision

/-! # Verify the deviation promise before reporting a decision

When there is no integer edge, termination is immediate. Otherwise the
recession test at the recovered matrix decides the deviation promise.
-/

namespace SLC.Concise.GuardOrbit
open Labels

variable {n r p m : ℕ} (P : Rows n r)

def deviation : Bool := decide (∀ z ∈ rays P (inputBits P), z.2 = chosen P z.1)

theorem has_edge : Branching.Successors.check P 1 = true ↔ ∃ x y, P.Step x y := by
  rw [Branching.Successors.check_iff]
  constructor
  · rintro ⟨x,y,h,_⟩
    exact ⟨x,y 0,h 0⟩
  · rintro ⟨x,y,h⟩
    exact ⟨x,fun _ => y,fun _ => h,fun _ _ _ => Subsingleton.elim _ _⟩

theorem deviation_iff (e : Branching.Successors.check P 1 = true) :
    deviation P = true ↔ ∃ M, RealDeviation P M := by
  rw [deviation,decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨chosen P,real_of_tested P _ (input_height P) (recover_size P _) h⟩
  · rintro ⟨M,h⟩
    obtain ⟨x,y,step⟩ := (has_edge P).mp e
    have edge : Separations.Over ℝ P (Bit.cast x) (Bit.cast y) :=
      (Bit.cast_iff P x y).mp step
    exact recover_tested P M (tested_of_real P M h edge _)

def checked (p m : ℕ) : Option Bool :=
  if Branching.Successors.check P 1 then
    if deviation P then terminates P p m else none
  else some true

theorem reports {answer : Bool} (ok : checked P p m = some answer) :
    answer = true ↔ ¬Nontermination P.Step := by
  unfold checked at ok
  split at ok
  · rename_i e
    split at ok
    · rename_i dev
      exact correct_answer P ((deviation_iff P e).mp dev) ok
    · contradiction
  · rename_i no
    obtain rfl := Option.some.inj ok
    exact iff_of_true rfl (fun ⟨_,x,_,h⟩ => no ((has_edge P).mpr ⟨_,_,h 0⟩))

theorem total (hf : Functional P) (bd : ∃ M, RealDeviation P M)
    (hp : 0 < p) (h : Poly (chosen P) p m) :
    ∃ answer, checked P p m = some answer ∧
      (answer = true ↔ ¬Nontermination P.Step) := by
  have ok : (checked P p m).isSome = true := by
    unfold checked
    split
    · rename_i edge
      rw [if_pos ((deviation_iff P edge).mpr bd)]
      exact (accepts P p m).mpr ⟨hf,hp,h⟩
    · rfl
  obtain ⟨answer,eq⟩ := Option.isSome_iff_exists.mp ok
  exact ⟨answer,eq,reports P eq⟩

end SLC.Concise.GuardOrbit
