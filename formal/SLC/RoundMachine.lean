import SLC.RoundGraph
import SLC.UniversalPrefix

/-!
# Machine-level obligations for Theorem 9

The prefixes in this file count executed register instructions. The
fixed machine is obtained from the two-input universal program. Its
compilation into a signed graph is an explicit remaining premise.
-/

namespace SLC.RoundMachine

open SLC.Register SLC.RoundGraph

variable {R L X : Type} [DecidableEq R] {M : L → Instr R L} {pc : L} {i j : R}
variable {r p : ℕ} {V : View X} {x y : X} {a : Trial}

/-- The extra e units account for the copy used to enforce the input
bound. The sum of the live machine registers is derived from its prefix. -/
theorem of_prefix [Fintype R] (hij : i ≠ j) {q : L} {s : R → ℕ}
    (steps : Universal.Steps M a.t pc (Universal.pairInput i j p a.e) q s)
    (clearing : a.total ≤ a.e + ∑ k, s k)
    (back : V.P y) (same : V.B y = V.B x) (input : a.e ≤ V.B x)
    (pulse : V.state y = Pulses.run (V.state x) (a.word p r))
    (safe : ∀ n ≤ (a.word p r).length,
      0 ≤ (Pulses.run (V.state x) ((a.word p r).take n)).Z) :
    Return V p r (Universal.valid M pc i j p) a x y :=
  ⟨back,same,input,by have := steps.input_bound hij; omega,⟨q,s,steps⟩,pulse,safe⟩

/-- A fixed two-input machine, with its two distinguished registers. -/
def IsUniversal (M : L → Instr R L) (pc : L) (i j : R) : Prop :=
  i ≠ j ∧ ∀ p e, Halts M pc (Universal.pairInput i j p e) ↔ ¬Source.Diverges p e

theorem IsUniversal.source (hu : IsUniversal M pc i j) (p e : ℕ) :
    (∀ t, Universal.valid M pc i j p e t) ↔ Source.Diverges p e := by
  rw [Universal.all_iff, hu.2, not_not]

/-- The two proof obligations can be checked before numbering the finite
control graph. Their target relation can use any state type. -/
structure Protocol (T : ℕ → X → X → Prop) (r : ℕ) (test : ℕ → ℕ → ℕ → Prop) where
  view : ℕ → View X
  read : ∀ p, Reads (T p) (view p) p r (test p)
  build : ∀ p, Builds (T p) (test p)

theorem Protocol.simulation {T : ℕ → X → X → Prop}
    (h : Protocol T r (Universal.valid M pc i j)) (hu : IsUniversal M pc i j) (p : ℕ) :
    Nontermination (T p) ↔ Source.SomeDivergence p :=
  (RoundGraph.nontermination_iff (h.read p) (h.build p) (Universal.truncate M pc i j p)).trans
    (exists_congr (hu.source p))

theorem theorem9 {v m d k : ℕ} {S : Grid.System v m d k}
    (hu : IsUniversal M pc i j) (h : Implements S r (Universal.valid M pc i j)) :
    Family.Specification (Family.rows S) :=
  h.theorem9 (Universal.truncate M pc i j) hu.source

/-- One finite machine works for every choice of dimensions and every
signed graph implementing its finite rounds. -/
theorem fixed_machine :
    ∃ (R L : Type) (_ : Fintype R) (_ : Fintype L) (de : DecidableEq R)
      (M : L → Instr R L) (pc : L) (i j : R), @IsUniversal R L de M pc i j ∧
        ∀ {v m d k r : ℕ} {S : Grid.System v m d k},
          Implements S r (@Universal.valid R L de M pc i j) →
            Family.Specification (Family.rows S) := by
  obtain ⟨R,L,fr,fl,de,M,pc,i,j,h⟩ := Universal.exists_pair
  exact ⟨R,L,fr,fl,de,M,pc,i,j,h,fun h' => theorem9 h h'⟩

end SLC.RoundMachine
