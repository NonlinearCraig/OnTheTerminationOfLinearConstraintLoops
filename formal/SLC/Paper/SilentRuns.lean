import Mathlib.Logic.Function.Iterate

/-! # Simulations with finite stretches of silent steps

Each source step takes a positive, possibly unbounded, number of target
steps. An observable event can occur only at a matched configuration.
-/

namespace SLC.Restarts

/-- Source time `n` is matched at a target time no earlier than `n`. -/
theorem matched_time {X Y : Type} (f : X → X) (g : Y → Y)
    (A : X → Prop) (B : Y → Prop) (Rel : X → Y → Prop)
    (step : ∀ x y, Rel x y → ((A x ↔ B y) ∧
      ∃ d : ℕ, Rel (f x) (g^[d+1] y) ∧ ∀ i < d, ¬ B (g^[i+1] y)))
    (x : X) (y : Y) (h : Rel x y) (n : ℕ) :
    ∃ t ≥ n, Rel (f^[n] x) (g^[t] y) := by
  induction n with
  | zero => exact ⟨0, Nat.le_refl 0, h⟩
  | succ n ih =>
    obtain ⟨t, ht, eq⟩ := ih
    obtain ⟨d, next, _⟩ := (step _ _ eq).2
    refine ⟨(d+1)+t, by omega, ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_add_apply]
    exact next

/-- An observable event at time `t` survives simulation at some time `k ≥ t`. -/
theorem emit_late {X Y : Type} (f : X → X) (g : Y → Y)
    (A : X → Prop) (B : Y → Prop) (Rel : X → Y → Prop)
    (step : ∀ x y, Rel x y → ((A x ↔ B y) ∧
      ∃ d : ℕ, Rel (f x) (g^[d+1] y) ∧ ∀ i < d, ¬ B (g^[i+1] y)))
    (x : X) (y : Y) (h : Rel x y) (t : ℕ) (event : A (f^[t] x)) :
    ∃ k ≥ t, B (g^[k] y) := by
  obtain ⟨k, ge, eq⟩ := matched_time f g A B Rel step x y h t
  exact ⟨k, ge, (step _ _ eq).1.mp event⟩

/-- The two runs agree both on eventual absence of events and on total
absence of events. No deterministically chosen timing function is needed. -/
theorem simulate {X Y : Type} (f : X → X) (g : Y → Y)
    (A : X → Prop) (B : Y → Prop) (Rel : X → Y → Prop)
    (step : ∀ x y, Rel x y → ((A x ↔ B y) ∧
      ∃ d : ℕ, Rel (f x) (g^[d+1] y) ∧ ∀ i < d, ¬ B (g^[i+1] y)))
    (x : X) (y : Y) (h : Rel x y) :
    ((∃ N, ∀ k ≥ N, ¬ A (f^[k] x)) ↔ ∃ N, ∀ k ≥ N, ¬ B (g^[k] y)) ∧
      ((∀ k, ¬ A (f^[k] x)) ↔ ∀ k, ¬ B (g^[k] y)) := by
  have quiet (u : X) (v : Y) (r : Rel u v) :
      (∀ k, ¬ A (f^[k] u)) ↔ ∀ k, ¬ B (g^[k] v) := by
    constructor
    · intro clean k
      induction k using Nat.strongRecOn generalizing u v with
      | ind k ih =>
        obtain ⟨eq, d, next, silent⟩ := step u v r
        cases k with
        | zero => exact fun b => clean 0 (eq.mpr b)
        | succ i =>
          by_cases hi : i < d
          · exact silent i hi
          have tail (j : ℕ) : ¬ A (f^[j] (f u)) := by
            rw [← Function.iterate_succ_apply]
            exact clean _
          have later := ih (i-d) (by omega) (f u) (g^[d+1] v) next tail
          rw [← Function.iterate_add_apply, show i-d+(d+1) = i.succ by omega] at later
          exact later
    · intro clean k event
      obtain ⟨t, _, hit⟩ := emit_late f g A B Rel step u v r k event
      exact clean t hit
  refine ⟨?_, quiet x y h⟩
  constructor
  · rintro ⟨n, clean⟩
    obtain ⟨t, _, eq⟩ := matched_time f g A B Rel step x y h n
    have after (j : ℕ) : ¬ A (f^[j] (f^[n] x)) := by
      rw [← Function.iterate_add_apply]
      exact clean _ (by omega)
    refine ⟨t, fun k hk => ?_⟩
    rw [← Nat.sub_add_cancel hk, Function.iterate_add_apply]
    exact (quiet _ _ eq).mp after _
  · rintro ⟨n, clean⟩
    refine ⟨n, fun k hk event => ?_⟩
    obtain ⟨t, ht, hit⟩ := emit_late f g A B Rel step x y h k event
    exact clean t (Nat.le_trans hk ht) hit

end SLC.Restarts
