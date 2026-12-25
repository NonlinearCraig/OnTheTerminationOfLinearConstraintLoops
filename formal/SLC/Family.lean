import SLC.Extend
import SLC.Parametric
import SLC.Covers
import SLC.Trials

/-!
# The one-coefficient family of Theorem 9

The graph is a parameter. The construction and the equivalences for
infinite runs and positive cycles are unconditional. The complexity lower
bound uses a simulation hypothesis on the original graph, well before the
waiting components and the compilation to matrices are added.
-/

namespace SLC.Family

open SLC.Grid SLC.Extend
open SLC.Budgets (Cycle)

variable {α : Type} [Primcodable α] {n r v m d k : ℕ}

/-- Many-one completeness for the arithmetical class in SLC.Source. -/
def SigmaComplete (P : α → Prop) : Prop :=
  Source.Sigma2 P ∧ ∀ {β : Type} [Primcodable β] {Q : β → Prop}, Source.Sigma2 Q → Q ≤₀ P

def PiComplete (P : α → Prop) : Prop :=
  Coding.Pi2 P ∧ ∀ {β : Type} [Primcodable β] {Q : β → Prop}, Coding.Pi2 Q → Q ≤₀ P

theorem SigmaComplete.complement {P : α → Prop} (h : SigmaComplete P) :
    PiComplete fun x => ¬ P x := by
  constructor
  · simpa only [Coding.Pi2, not_not] using h.1
  · intro β inst Q hq
    obtain ⟨f,hf,spec⟩ := h.2 hq
    exact ⟨f,hf,fun x => not_not.symm.trans (not_congr (spec x))⟩

/-- The rational fixed point is written in numerator form. -/
structure Member (P : Rows n r) : Prop where
  binary : ∀ {x y z w}, P.Step x y → P.Step x z → P.Step x w → y = z ∨ y = w ∨ z = w
  lengths : ∀ l, ∃ x, PathFrom P.Step x l
  opposite : ∃ x y z w, P.Step x y ∧ P.Step z w ∧ y - x = -(w - z) ∧ y ≠ x
  acyclic : ¬Cycle P.Step
  grid : ∀ q : ℕ, 2 ≤ q → ∃ x : Vec n, ∀ i, (P.rhs i : ℚ) ≤
    (∑ j, (P.A i j : ℚ) * (x j / (q : ℚ))) + ∑ j, (P.B i j : ℚ) * (x j / (q : ℚ))

theorem Member.no_depth {P : Rows n r} (h : Member P) : ¬Ranking.HasDepth P.Step := by
  obtain ⟨_,_,_,_,a,b,e,_⟩ := h.opposite
  exact Ranking.opposite a b e

/-- The varying entry is exactly p, with all other entries fixed.
The final field states that the ordinary encoded input is primitive recursive. -/
structure Matrices (P : ℕ → Rows (n+1) (r+1)) : Prop where
  value : ∀ p, (P p).A 0 0 = (p : ℤ)
  fixed : ∀ p, (P p).rhs = (P 0).rhs ∧ (P p).B = (P 0).B ∧
    ∀ i j, ¬(i = 0 ∧ j = 0) → (P p).A i j = (P 0).A i j
  primitive : Primrec fun p => (P p).toInput

/-- All properties concern the same fixed matrices and the same parameter. -/
structure Specification (P : ℕ → Rows (n+1) (r+1)) : Prop where
  matrices : Matrices P
  members : ∀ p, Member (P p)
  nontermination : SigmaComplete fun p => Nontermination (P p).Step
  termination : PiComplete fun p => ¬Nontermination (P p).Step

theorem Specification.uniform {P : ℕ → Rows (n+1) (r+1)} (h : Specification P) :
    SigmaComplete Coding.NT ∧ PiComplete (fun z => ¬Coding.NT z) := by
  have red : (fun p => Nontermination (P p).Step) ≤₀ Coding.NT :=
    ⟨_, h.matrices.primitive.to_comp, fun p => (P p).decode_nt.symm⟩
  have complete : SigmaComplete Coding.NT :=
    ⟨Coding.uniform_upper, fun hq => (h.nontermination.2 hq).trans red⟩
  exact ⟨complete, complete.complement⟩

variable (S : System v m d k)

/-- A fixed dimension, fixed row count and a single variable entry.
The graph system's original value of p is overwritten. -/
def rows (p : ℕ) :
    Rows ((m+3)+(d+3)+1) (System.count (v+2) (m+3) (d+3) (k+2) + 1) :=
  ((system S).withCode p).compile

private theorem first_entry (p : ℕ) : (S.withCode p).compile.A 0 0 = (p : ℤ) := by
  let e : Vec (m+d+1) := Rows.unitVec 0
  change (p : ℤ) * e 0 - ((decode (m := m) e).1.2 S.c - (decode (m := m) e).1.2 S.a) = _
  have hz (i : Fin (m+d)) : (0 : Fin (m+d+1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  simp [e, Rows.unitVec, decode, Selectors.unpack, Fin.tail, hz]

theorem matrices : Matrices (rows S) := by
  refine ⟨first_entry (system S), fun p => ?_, (system S).code_pr⟩
  obtain ⟨hr,hb,ha⟩ := (system S).coefficients p
  refine ⟨hr,hb,fun i j h => ?_⟩
  simpa only [rows, if_neg h, add_zero] using ha i j

theorem nt_iff (p : ℕ) :
    Nontermination (rows S p).Step ↔ Nontermination ((S.withCode p).Step 1) :=
  rows_nontermination (S.withCode p)

theorem positive_cycle_iff (p : ℕ) :
    Cycle (rows S p).Step ↔ Cycle ((S.withCode p).Step 1) :=
  rows_cycle (S.withCode p)

theorem member (hb : S.G.Binary) (p : ℕ) (hc : ¬Cycle ((S.withCode p).Step 1)) :
    Member (rows S p) := by
  have h := loops (S.withCode p)
  refine ⟨(system (S.withCode p)).binary (Extend.binary (S.withCode p) hb),
    h.rows_lengths, h.rows_opposite, mt (positive_cycle_iff S p).mp hc, ?_⟩
  intro q hq
  obtain ⟨x,hx⟩ := h.rows_grid q hq
  exact ⟨x, (grid_iff (rows S p) (show 0 < q by omega) x x).mp hx⟩

/-- A many-one lower bound suffices for completeness. The upper bound
holds for every signed selector graph. -/
theorem complete
    (hard : Source.SomeDivergence ≤₀ fun p => Nontermination ((S.withCode p).Step 1)) :
    SigmaComplete fun p => Nontermination (rows S p).Step := by
  have red : (fun p => Nontermination ((S.withCode p).Step 1)) ≤₀
      fun p => Nontermination (rows S p).Step :=
    ⟨id, Computable.id, fun p => (nt_iff S p).symm⟩
  exact ⟨(system S).family_upper, fun hq => ((Source.hardness hq).trans hard).trans red⟩

theorem of_hardness (hb : S.G.Binary) (hc : ∀ p, ¬Cycle ((S.withCode p).Step 1))
    (hard : Source.SomeDivergence ≤₀ fun p => Nontermination ((S.withCode p).Step 1)) :
    Specification (rows S) :=
  ⟨matrices S, fun p => member S hb p (hc p), complete S hard, (complete S hard).complement⟩

/-- The conditional form of Theorem 9 at the signed graph interface. -/
theorem theorem9 (hb : S.G.Binary) (hc : ∀ p, ¬Cycle ((S.withCode p).Step 1))
    (sim : ∀ p, Nontermination ((S.withCode p).Step 1) ↔ Source.SomeDivergence p) :
    Specification (rows S) :=
  of_hardness S hb hc ⟨id, Computable.id, fun p => (sim p).symm⟩

/-- The corresponding interface for the completed-trial semantics. -/
theorem of_trials (hb : S.G.Binary) (hc : ∀ p, ¬Cycle ((S.withCode p).Step 1))
    (regs : ℕ) (sim : ∀ p, Nontermination ((S.withCode p).Step 1) ↔
      Nonempty (Trials.Trace p regs (Trials.survivesFuel p))) :
    Specification (rows S) :=
  theorem9 S hb hc fun p => (sim p).trans (Trials.source_iff p regs)

end SLC.Family
