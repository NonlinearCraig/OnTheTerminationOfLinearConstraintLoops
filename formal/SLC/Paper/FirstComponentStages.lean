import SLC.Source

/-!
# The finite-output source problem in Theorem 56

Take the universal program from Source.search_code. At stage t, select
the least e ≤ t on which the program has not halted within evaluator
fuel t, with default t+1. The output bit records a change of candidate.
This is an effective sequence of stages, not a claim about the number of
instructions needed to execute one stage.
-/

namespace SLC.OutputStages

open Nat.Partrec (Code)
open Denumerable

def candidate (p t : ℕ) : ℕ :=
  t + 1 - Nat.findGreatest
    (fun i => Code.evaln t (ofNat Code p) (t + 1 - i) = none) (t+1)

def output (p t : ℕ) : Prop := candidate p t ≠ candidate p (t+1)

def FiniteOutputs (p : ℕ) : Prop := ∃ N, ∀ t ≥ N, ¬ output p t

theorem candidate_pr : Primrec fun x : ℕ × ℕ => candidate x.1 x.2 := by
  have inc : Primrec fun x : ℕ × ℕ => x.2+1 := Primrec.succ.comp Primrec.snd
  apply Primrec.nat_sub.comp inc
  apply Primrec.nat_findGreatest (p := fun x i =>
    Code.evaln x.2 (ofNat Code x.1) (x.2+1-i) = none) inc
  exact Primrec.eq.comp (Code.primrec_evaln.comp
    (((Primrec.snd.comp Primrec.fst).pair ((Primrec.ofNat Code).comp
      (Primrec.fst.comp Primrec.fst))).pair
      (Primrec.nat_sub.comp (inc.comp Primrec.fst) Primrec.snd))) (Primrec.const none)

theorem output_pr : PrimrecPred fun x : ℕ × ℕ => output x.1 x.2 :=
  (Primrec.eq.comp candidate_pr (candidate_pr.comp
    (Primrec.fst.pair (Primrec.succ.comp Primrec.snd)))).not

private theorem minimal {p t e : ℕ} (u : Code.evaln t (ofNat Code p) e = none) :
    candidate p t ≤ e := by
  unfold candidate
  by_cases et : e ≤ t
  · have r : Code.evaln t (ofNat Code p) (t+1-(t+1-e)) = none := by
      rw [show t+1-(t+1-e) = e by omega,u]
    have m := Nat.le_findGreatest (P := fun i => Code.evaln t (ofNat Code p) (t+1-i) = none)
      (show t+1-e ≤ t+1 by omega) r
    omega
  · omega

private theorem alive {p t : ℕ} (h : candidate p t ≤ t) :
    Code.evaln t (ofNat Code p) (candidate p t) = none := by
  unfold candidate at *
  apply Nat.findGreatest_of_ne_zero
    (P := fun i => Code.evaln t (ofNat Code p) (t+1-i) = none) (n := t+1) rfl
  omega

private theorem earlier {p e i j : ℕ} (ij : i ≤ j) (h : Code.evaln j (ofNat Code p) e = none) :
    Code.evaln i (ofNat Code p) e = none := by
  cases a : Code.evaln i (ofNat Code p) e with
  | none => rfl
  | some v =>
    have m : v ∈ Code.evaln j (ofNat Code p) e := Code.evaln_mono ij a
    rw [h] at m
    cases m

theorem monotone (p : ℕ) : Monotone (candidate p) := by
  intro i j ij
  by_cases h : candidate p j ≤ j
  · exact minimal (earlier ij (alive h))
  · have b : candidate p i ≤ i+1 := Nat.sub_le _ _
    omega

private theorem stationary (f : ℕ → ℕ) (m : Monotone f) (e : ℕ)
    (b : ∀ t, f t ≤ e) : ∃ N, ∀ t ≥ N, f t = f N := by
  induction e with
  | zero => exact ⟨0,fun t _ => by have := b 0; have := b t; omega⟩
  | succ e ih =>
    by_cases h : ∃ t, f t = e+1
    · obtain ⟨N,hN⟩ := h
      exact ⟨N,fun t u => le_antisymm ((b t).trans_eq hN.symm) (m u)⟩
    · exact ih (fun t => by have := b t; have : f t ≠ e+1 := fun a => h ⟨t,a⟩; omega)

theorem finite_iff (p : ℕ) : FiniteOutputs p ↔ Source.SomeDivergence p := by
  constructor
  · rintro ⟨N,b⟩
    have stable (n : ℕ) (h : N ≤ n) : candidate p n = candidate p N := by
      induction n, h using Nat.le_induction with
      | base => rfl
      | succ n hn ih => exact (not_not.mp (b n hn)).symm.trans ih
    refine ⟨candidate p N, ?_⟩
    rw [Source.Diverges,Source.halts_iff]
    rintro ⟨i,hi⟩
    let j := N+i+candidate p N
    have z := stable j (by unfold j; omega)
    have u := alive (show candidate p j ≤ j by unfold j at *; omega)
    rw [z] at u
    rw [earlier (show i ≤ j by unfold j; omega) u] at hi
    contradiction
  · rintro ⟨e,he⟩
    rw [Source.Diverges,Source.halts_iff] at he
    have b (t : ℕ) : candidate p t ≤ e := by
      apply minimal
      cases h : Code.evaln t (ofNat Code p) e with
      | none => rfl
      | some a => exact (he ⟨t,by rw [h]; rfl⟩).elim
    obtain ⟨N,hN⟩ := stationary _ (monotone p) e b
    exact ⟨N,fun t u hit => hit ((hN t u).trans (hN _ (by omega)).symm)⟩

theorem complete {α : Type} [Primcodable α] {P : α → Prop} :
    Source.Sigma2 P ↔ P ≤₀ FiniteOutputs := by
  have e : FiniteOutputs = Source.SomeDivergence := funext fun p => propext (finite_iff p)
  rw [e,Source.complete]

end SLC.OutputStages
