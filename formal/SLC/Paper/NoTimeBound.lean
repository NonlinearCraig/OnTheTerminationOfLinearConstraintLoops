import SLC.Paper.RegisterRestarts
import SLC.Paper.SilentRuns
import SLC.ReachableBounds

/-! # No computable upper bound on the last restart

Testing a finite list of proposed divergent inputs cannot succeed on
every partial program. Running those inputs consecutively therefore gives
arbitrarily late halts even among runs with only finitely many halts.
-/

namespace SLC.Restarts

open Nat.Partrec (Code)
open Denumerable

/-- For some partial program all inputs through the computable cutoff halt. -/
theorem late_divergence (f : ℕ → ℕ) (hf : Computable f) :
    ∃ p, Source.SomeDivergence p ∧ ∀ e ≤ f p, ¬ Source.Diverges p e := by
  have hard : Family.SigmaComplete Source.SomeDivergence :=
    ⟨Source.membership, fun h => Source.hardness h⟩
  have spec : Consequences.Checks Source.SomeDivergence
      (fun z : ℕ × ℕ => Source.Diverges z.1 z.2) := fun _ => Iff.rfl
  have bad : REPred fun z : ℕ × ℕ => ¬ Source.Diverges z.1 z.2 := by
    have universal : Partrec fun z : ℕ × ℕ => (ofNat Code z.1).eval z.2 :=
      Code.eval_part.comp ((Computable.ofNat Code).comp Computable.fst) Computable.snd
    exact universal.dom_re.of_eq fun _ => not_not.symm
  have listed : Computable fun p => List.range (f p + 1) :=
    Primrec.list_range.to_comp.comp ((Primrec.nat_add.comp Primrec.id (Primrec.const 1)).to_comp.comp hf)
  obtain ⟨p, div, miss⟩ := ReachableBounds.no_shortlist hard spec bad listed
  exact ⟨p, div, fun e he => miss e (List.mem_range.mpr (Nat.lt_succ_of_le he))⟩

variable {R L : Type} [DecidableEq R]
  {M : L → Register.Instr R L} {pc : L} {i j : R}

/-- On the restarted universal machine, a halt occurs no earlier than the
prescribed time for some program with a divergent input. -/
theorem late_halt
    (ok : ∀ p e, Register.Halts M pc (Universal.pairInput i j p e) ↔ ¬ Source.Diverges p e)
    (f : ℕ → ℕ) (hf : Computable f) :
    ∃ p, Source.SomeDivergence p ∧
      ∃ t ≥ f p, M ((tick M pc i j)^[t] (initial pc i j p)).1 = .halt := by
  obtain ⟨p, div, prior⟩ := late_divergence f hf
  obtain ⟨t, ht, at_t⟩ := reaches ok p (f p) (fun e he => prior e he.le)
  obtain ⟨k, hit, _⟩ := restart ((ok p (f p)).mpr (prior _ le_rfl)) pc i j p (f p)
  refine ⟨p, div, k+t, by omega, ?_⟩
  rw [Function.iterate_add_apply, at_t]
  exact hit

end SLC.Restarts
