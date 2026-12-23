import SLC.UniversalPair

/-! # Restarting the universal machine on consecutive inputs

The program parameter and input counter are kept separately from the
working registers, so every halt starts a fresh simulation.
-/

namespace SLC.Restarts

variable {R L : Type} [DecidableEq R]

/-- Program counter, register file, program parameter and current input. -/
abbrev Config (R L : Type) := L × (R → ℕ) × ℕ × ℕ

def tick (M : L → Register.Instr R L) (pc : L) (i j : R) (x : Config R L) : Config R L :=
  match M x.1 with
  | .halt => (pc, Universal.pairInput i j x.2.2.1 (x.2.2.2 + 1), x.2.2.1, x.2.2.2 + 1)
  | .inc r l => (l, Function.update x.2.1 r (x.2.1 r + 1), x.2.2)
  | .branch r z l => if x.2.1 r = 0 then (z, x.2)
      else (l, Function.update x.2.1 r (x.2.1 r - 1), x.2.2)

def initial (pc : L) (i j : R) (p : ℕ) : Config R L :=
  (pc, Universal.pairInput i j p 0, p, 0)

variable {M : L → Register.Instr R L} {pc : L} {i j : R}

/-- A terminating simulation reaches a halt and then restarts on the next
input. Both facts refer to the same halt time. -/
theorem restart {q : L} {s : R → ℕ} (h : Register.Halts M q s)
    (pc : L) (i j : R) (p e : ℕ) :
    ∃ k : ℕ, M ((tick M pc i j)^[k] (q, s, p, e)).1 = .halt ∧
      (tick M pc i j)^[k+1] (q, s, p, e) =
        (pc, Universal.pairInput i j p (e+1), p, e+1) := by
  induction h with
  | done op =>
    refine ⟨0, op, ?_⟩
    simp [tick, op]
  | inc op _ ih =>
    obtain ⟨k, hk, next⟩ := ih
    refine ⟨k+1, ?_, ?_⟩
    · rw [Function.iterate_succ_apply]
      simpa only [tick, op] using hk
    · rw [Function.iterate_succ_apply]
      simpa only [tick, op] using next
  | zero op hz _ ih =>
    obtain ⟨k, hk, next⟩ := ih
    refine ⟨k+1, ?_, ?_⟩
    · rw [Function.iterate_succ_apply]
      simpa only [tick, op, if_pos hz] using hk
    · rw [Function.iterate_succ_apply]
      simpa only [tick, op, if_pos hz] using next
  | pos op hp _ ih =>
    obtain ⟨k, hk, next⟩ := ih
    refine ⟨k+1, ?_, ?_⟩
    · rw [Function.iterate_succ_apply]
      simpa only [tick, op, if_neg hp.ne'] using hk
    · rw [Function.iterate_succ_apply]
      simpa only [tick, op, if_neg hp.ne'] using next

/-- Any observed halt implies termination of the simulation that was
running at the start, even if earlier halts have occurred. -/
theorem halts_of_hit {x : Config R L} {k : ℕ}
    (hit : M ((tick M pc i j)^[k] x).1 = .halt) : Register.Halts M x.1 x.2.1 := by
  induction k generalizing x with
  | zero => exact .done hit
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hit
    have tail := ih hit
    cases op : M x.1 with
    | halt => exact .done op
    | inc r l => exact .inc op (by simpa only [tick, op] using tail)
    | branch r z l =>
      by_cases hz : x.2.1 r = 0
      · exact .zero op hz (by simpa only [tick, op, if_pos hz] using tail)
      · exact .pos op (Nat.pos_of_ne_zero hz) (by simpa only [tick, op, if_neg hz] using tail)

variable (ok : ∀ p e, Register.Halts M pc (Universal.pairInput i j p e) ↔ ¬ Source.Diverges p e)

include ok in
/-- At the start of any input, absence of all future halts characterizes
divergence on that specific input. -/
theorem never_halt_from (p e : ℕ) :
    (∀ k : ℕ, M ((tick M pc i j)^[k] (pc, Universal.pairInput i j p e, p, e)).1 ≠ .halt) ↔
      Source.Diverges p e := by
  constructor
  · intro no
    by_contra nd
    obtain ⟨k, hit, _⟩ := restart ((ok p e).mpr nd) pc i j p e
    exact no k hit
  · intro div k hit
    exact (ok p e).mp (halts_of_hit hit) div

include ok in
theorem never_halt (p : ℕ) :
    (∀ k : ℕ, M ((tick M pc i j)^[k] (initial pc i j p)).1 ≠ .halt) ↔
      Source.Diverges p 0 :=
  never_halt_from ok p 0

include ok in
/-- Every input preceding the first divergence costs at least one tick. -/
theorem reaches (p e : ℕ) (before : ∀ a < e, ¬ Source.Diverges p a) :
    ∃ t ≥ e, (tick M pc i j)^[t] (initial pc i j p) =
      (pc, Universal.pairInput i j p e, p, e) := by
  induction e with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ e ih =>
    obtain ⟨t, ht, at_t⟩ := ih (fun a ha => before a (Nat.lt_succ_of_lt ha))
    obtain ⟨k, _, next⟩ := restart ((ok p e).mpr (before e (Nat.lt_succ_self e))) pc i j p e
    refine ⟨(k+1) + t, by omega, ?_⟩
    rw [Function.iterate_add_apply, at_t]
    exact next

include ok in
/-- Finitely many restarts are equivalent to divergence on some input.
In the reverse implication take the least divergent input. -/
theorem eventually_no_halt (p : ℕ) :
    (∃ N, ∀ k ≥ N, M ((tick M pc i j)^[k] (initial pc i j p)).1 ≠ .halt) ↔
      Source.SomeDivergence p := by
  classical
  constructor
  · rintro ⟨N, after⟩
    by_contra no
    have nd (e : ℕ) : ¬ Source.Diverges p e := fun h => no ⟨e, h⟩
    obtain ⟨t, ht, at_t⟩ := reaches ok p N (fun e _ => nd e)
    obtain ⟨k, hit, _⟩ := restart ((ok p N).mpr (nd N)) pc i j p N
    apply after (k+t) (by omega)
    rw [Function.iterate_add_apply, at_t]
    exact hit
  · intro some
    change ∃ e, Source.Diverges p e at some
    obtain ⟨t, _, at_t⟩ := reaches ok p (Nat.find some) (fun _ h => Nat.find_min some h)
    refine ⟨t, fun k hk => ?_⟩
    rw [← Nat.sub_add_cancel hk, Function.iterate_add_apply, at_t]
    exact (never_halt_from ok p (Nat.find some)).mpr (Nat.find_spec some) (k-t)

end SLC.Restarts
