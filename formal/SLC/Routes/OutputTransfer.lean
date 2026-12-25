import SLC.Paper.TapeColumns

/-! # Transfer of output predicates through variable-duration tape sweeps

Every logical tick takes at least one tape instruction. Only its initial
boundary may emit. Neither a uniform bound on sweep times nor an inverse
time change is needed for the two reductions in Theorem 56.
-/

namespace SLC.OutputTransfer

variable {X Y : Type} {f : X → X} {g : Y → Y}
  {A : X → Prop} {B : Y → Prop} {R : X → Y → Prop}

def Simulates (f : X → X) (g : Y → Y) (A : X → Prop) (B : Y → Prop)
    (R : X → Y → Prop) : Prop :=
  ∀ x y, R x y → (A x ↔ B y) ∧
    ∃ n : ℕ, R (f x) (g^[n+1] y) ∧ ∀ i < n, ¬B (g^[i+1] y)

variable (h : Simulates f g A B R)
include h

theorem boundary {x : X} {y : Y} (r : R x y) (k : ℕ) :
    ∃ t ≥ k, R (f^[k] x) (g^[t] y) := by
  induction k with
  | zero => exact ⟨0,le_rfl,r⟩
  | succ k ih =>
    obtain ⟨t,b,hr⟩ := ih
    obtain ⟨n,e,_⟩ := (h _ _ hr).2
    exact ⟨n+1+t,by omega,by rw [Function.iterate_succ_apply',Function.iterate_add_apply]; exact e⟩

theorem silence {x : X} {y : Y} (r : R x y) (s : ∀ k : ℕ, ¬ A (f^[k] x))
    (t : ℕ) : ¬ B (g^[t] y) := by
  induction t using Nat.strong_induction_on generalizing x y with
  | ind t ih =>
    obtain ⟨v,n,e,d⟩ := h _ _ r
    cases t with
    | zero => exact mt v.mpr (s 0)
    | succ t =>
      by_cases a : t < n
      · exact d t a
      · have next (j : ℕ) : ¬ A (f^[j] (f x)) := by
          rw [← Function.iterate_succ_apply]
          exact s _
        have b := ih (t-n) (by omega) e next
        rw [← Function.iterate_add_apply,show t-n+(n+1) = t+1 by omega] at b
        exact b

theorem never {x : X} {y : Y} (r : R x y) :
    (∀ t : ℕ, ¬ B (g^[t] y)) ↔ ∀ k : ℕ, ¬ A (f^[k] x) := by
  refine ⟨fun s k => ?_,silence h r⟩
  obtain ⟨t,_,e⟩ := boundary h r k
  exact mt (h _ _ e).1.mp (s t)

theorem eventually {x : X} {y : Y} (r : R x y) :
    (∃ N, ∀ t ≥ N, ¬ B (g^[t] y)) ↔ ∃ M, ∀ k ≥ M, ¬ A (f^[k] x) := by
  constructor
  · rintro ⟨N,s⟩
    refine ⟨N,fun k hk => ?_⟩
    obtain ⟨t,b,e⟩ := boundary h r k
    exact mt (h _ _ e).1.mp (s t (hk.trans b))
  · rintro ⟨M,s⟩
    obtain ⟨t,_,e⟩ := boundary h r M
    refine ⟨t,fun k hk => ?_⟩
    rw [← Nat.sub_add_cancel hk,Function.iterate_add_apply]
    apply silence h e
    intro j
    rw [← Function.iterate_add_apply]
    exact s _ (by omega)

end SLC.OutputTransfer
