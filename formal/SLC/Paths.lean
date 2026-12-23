import Std

/-!
Lengths count transitions. A finite witness uses a total sequence whose
entries after the endpoint are immaterial. No finite branching is assumed.
-/

namespace SLC

variable {α : Type} (R : α → α → Prop)

def PathFrom (z : α) (n : Nat) : Prop :=
  ∃ x : Nat → α, x 0 = z ∧ ∀ t < n, R (x t) (x (t+1))

def RunFrom (z : α) : Prop :=
  ∃ x : Nat → α, x 0 = z ∧ ∀ t, R (x t) (x (t+1))

def Nontermination : Prop := ∃ z, RunFrom R z

def Deep (z : α) : Prop := ∀ n, PathFrom R z n

theorem run_deep {z : α} (h : RunFrom R z) : Deep R z := by
  obtain ⟨x, hx, hr⟩ := h
  exact fun _ => ⟨x, hx, fun t _ => hr t⟩

/-- Iterate the successor property on the subtype of viable states. -/
theorem run_of_progress (P : α → Prop)
    (step : ∀ z, P z → ∃ w, R z w ∧ P w) (z : α) (hz : P z) : RunFrom R z := by
  have hs : ∀ a : Subtype P, ∃ b : Subtype P, R a.val b.val := by
    intro a
    obtain ⟨w, hw, hv⟩ := step a.val a.property
    exact ⟨⟨w, hv⟩, hw⟩
  let f := fun a => Classical.choose (hs a)
  let u := Nat.rec (motive := fun _ => Subtype P) ⟨z,hz⟩ (fun _ a => f a)
  exact ⟨fun t => (u t).val, rfl, fun t => Classical.choose_spec (hs (u t))⟩

/-- The introductory loop. Its integer trajectories have a strict
natural-valued descent, even for negative states. -/
def thirds (x y : Int) : Prop := 3 * y = x + 1

theorem thirds_terminates : ¬ Nontermination thirds := by
  rintro ⟨_, x, _, h⟩
  have bound (t : Nat) : (2 * x t - 1).natAbs + t ≤ (2 * x 0 - 1).natAbs := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hs := h t
      unfold thirds at hs
      omega
  have := bound ((2 * x 0 - 1).natAbs + 1)
  omega

theorem thirds_unbounded (n : Nat) : ∃ z, PathFrom thirds z n := by
  induction n with
  | zero => exact ⟨0, fun _ => 0, rfl, by intro t ht; omega⟩
  | succ n ih =>
    obtain ⟨z, x, hx, hr⟩ := ih
    refine ⟨3*z-1, fun t => match t with | 0 => 3*z-1 | k+1 => x k, rfl, ?_⟩
    rintro (_|k) ht
    · change 3 * x 0 = 3*z-1+1
      omega
    · exact hr k (by omega)

end SLC
