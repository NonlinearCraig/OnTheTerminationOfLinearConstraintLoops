import SLC.Paper.SignalFamily
import SLC.Paper.SignalTuple
import SLC.Paper.SignalHeight
import SLC.Paper.NoTimeBound
import SLC.Paper.LateMagnitude

/-!
# Corollary 60 on the fixed family

There are finite-output computations with an output later than any
computable cutoff. The quantitative first-component inequality therefore
forces the numerator of the q coefficient alone beyond any prescribed
computable bit budget. This does not require a bit bound on the intercept.
-/

namespace SLC.Sweep
open Restarts StackCode Bellman FlowRows SignalBridge SingleStart StackConsequences

def Late (O : ℕ → ℕ → Prop) : Prop :=
  ∀ f : ℕ → ℕ, Computable f → ∃ p, Source.SomeDivergence p ∧ ∃ t ≥ f p, O p t

theorem late_signal : ∃ O, SourceOutput O ∧ Late O ∧ Nonempty (SignalData O) := by
  classical
  obtain ⟨R,L,fr,fl,de,M,pc,i,j,_,ok⟩ := Universal.exists_pair
  letI : Fintype (Cell R) := by unfold Cell; infer_instance
  letI : DecidableEq (Cell R) := Classical.typeDecidableEq _
  letI : Fintype (Cell R → Cell R) := inferInstance
  letI : Fintype (Cell R → Cell R → Cell R) := inferInstance
  letI : Fintype (Local (Cell R)) := by unfold Local; infer_instance
  letI : Fintype (Control (Cell R) L) := by unfold Control; infer_instance
  letI : Nonempty (Control (Cell R) L) := ⟨.inl pc⟩
  let O := fun n => Iteration.emitted none (prog M pc i j) (out M) (input pc i n)
  refine ⟨O,simulation M pc i j ok,?_,compile_tape none (some (mark i))
    (some (fun _ => false)) (Sum.inl pc : Control (Cell R) L) (prog M pc i j) (out M)⟩
  intro f hf
  obtain ⟨p,hp,t,ht,halt⟩ := late_halt ok f hf
  have h : Implements (fun _ => false) (fun _ => true) (rule M pc i j)
      (tick M pc i j) Prod.fst bits :=
    ⟨rule_pc M pc i j,rule_bits M pc i j,rule_blank M pc i j⟩
  obtain ⟨k,hk,hit⟩ := emit_late (tick M pc i j)
    (move (fun _ => false) (fun _ => true) (rule M pc i j))
    (fun x => M x.1 = .halt) (fun y => out M y.state)
    (Represents (fun _ => false) Prod.fst bits)
    (h.block (fun q => M q = .halt)) _ _ (init_represented pc i j p) t halt
  exact ⟨p,hp,k,ht.trans hk,hit⟩

def UnboundedHeight (E : ℕ → Relation) : Prop :=
  ∀ g : ℕ → ℕ, Computable g →
    ∃ p, (∃ a b, Ranks (E p) a b) ∧
      ∀ a b, Ranks (E p) a b → g p < (a 3).num.natAbs.log2+1

theorem large_coefficients {E : ℕ → Relation} {O : ℕ → ℕ → Prop}
    (spec : Spec E) (late : Late O) {L : ℕ} {C δ : ℝ}
    (pos : 0 < C) (gap : 0 < δ) (grow : C < (L:ℝ)^2)
    (est : ∀ p, SignalHeight.Estimate (E p) L C δ (O p)) :
    UnboundedHeight E := by
  intro g hg
  have b : 1 < (L:ℝ)^2/C := (one_lt_div pos).mpr grow
  obtain ⟨p,hp,large⟩ := large_signal late b gap g hg
  refine ⟨p,one_ranks ((spec.synthesize p).mpr hp),fun a y rank => ?_⟩
  obtain ⟨f,hf⟩ := StackConsequences.split rank
  exact large (a 3) (est p (a 3) ⟨f,a 2,a 4,a 13,hf⟩)

/-- The bit budget may depend on any computable size of the actual
rational parameter pair, with an arbitrary computable growth function. -/
theorem UnboundedHeight.size {E : Parameter → Relation} {input : ℕ → Parameter}
    (h : UnboundedHeight (E ∘ input)) (eff : Computable input)
    {size : Parameter → ℕ} (hs : Computable size) {limit : ℕ → ℕ} (hl : Computable limit) :
    ∃ p, (∃ a b, Ranks (E (input p)) a b) ∧
      ∀ a b, Ranks (E (input p)) a b →
        limit (size (input p)) < (a 3).num.natAbs.log2+1 :=
  h (limit ∘ size ∘ input) (hl.comp (hs.comp eff))

theorem corollary60 :
    ∃ (O : ℕ → ℕ → Prop) (s : SignalData O) (U : Finset (Row s.M → ℚ)),
      Primrec s.param ∧ (∀ p, 0 < (s.param p).2) ∧
      ∀ D : ℝ → Prop, (∀ n : ℕ, D n) →
        Spec (s.loop U D ∘ s.param) ∧ UnboundedHeight (s.loop U D ∘ s.param) := by
  obtain ⟨O,src,late,⟨s⟩⟩ := late_signal
  obtain ⟨U,ok⟩ := SignalHeight.uniform s.M
  refine ⟨O,s,U,s.effective,s.denom,fun D hD => ?_⟩
  have cp : 0 < (s.C : ℝ) := by exact_mod_cast s.positive
  have dp : 0 < (s.δ : ℝ) := Rat.cast_pos.mpr s.gap
  have grow : (s.C:ℝ) < ((s.C+2 : ℕ):ℝ)^2 := by push_cast; nlinarith
  have h (p : ℕ) := ok _ s.μ (s.cube p) s.prob (s.C+2) s.C s.δ (by omega) cp dp grow
    (O p) (s.signal p) D hD
  have spec : Spec (s.loop U D ∘ s.param) := specification src (fun p => (h p).1)
  exact ⟨spec,large_coefficients spec late cp dp grow (fun p => (h p).2)⟩

end SLC.Sweep
