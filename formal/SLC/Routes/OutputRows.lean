import SLC.Routes.OutputFraction
import SLC.Routes.OutputRank

/-! # Theorem 56 from one finite machine and one scalar input

The tape program, finite rule table, Bellman model, coefficients of the
readout, row template and clock base are chosen before p. The same two
integers encode the input fraction over all three domains.
-/

namespace SLC.OutputRows
open OutputMachine OutputRank Bellman FlowRows SignalBridge SingleStart
open StackConsequences

structure Template where
  model : Model ℚ 4
  readout : Four
  base : ℕ
  rows : Finset (Row model → ℚ)

def Template.edge (S : Template) (D : ℝ → Prop) (z : Fraction) : Edge :=
  Live S.model S.rows (vector z) S.readout 2 D S.base

def Domain (D : ℝ → Prop) : Prop := D = onZ ∨ D = onQ ∨ D = onR

structure Realizes (p : ℕ) (E : Edge) : Prop where
  check : Verify E ↔ Source.Diverges p 0
  fixed : ∀ d, 0 < d → (AtDepth E d ↔ Source.SomeDivergence p)
  unbounded : SomeDepth E ↔ Source.SomeDivergence p
  length : ∀ (w : ℕ → Point 4) (n : ℕ), (w 0).2 = 0 →
    (∀ t < n, E (w t) (w (t+1))) → n ≤ 2*⌊(w 0).1.c / 2⌋₊ + 1

theorem Realizes.terminates {p : ℕ} {E : Edge} (h : Realizes p E)
    (w : ℕ → Point 4) (start : (w 0).2 = 0) : ¬∀ t, E (w t) (w (t+1)) := by
  intro run
  have b := h.length w (2*⌊(w 0).1.c / 2⌋₊ + 2) start (fun t _ => run t)
  omega

theorem of_events {p : ℕ} {E : Edge} {O : ℕ → Prop} (h : Outcome E O)
    (silent : (∀ t, ¬ O t) ↔ Source.Diverges p 0)
    (finite : (∃ N, ∀ t ≥ N, ¬ O t) ↔ Source.SomeDivergence p) :
    Realizes p E :=
  ⟨verify_iff.trans (h.1.trans silent),fun _ d => (depth_iff h d).trans finite,
    (some_iff h).trans finite,h.2.2.2⟩

structure Instance (S : Template) (p : ℕ) (z : Fraction) : Prop where
  positive : 0 < z.2
  cube : Cube (vector z)
  correct : ∀ D, Domain D → Realizes p (S.edge D z)

theorem fixed_rows :
    ∃ (S : Template) (f : ℕ → Fraction), Prob S.readout ∧ 2 ≤ S.base ∧
      Primrec f ∧ ∀ p, Instance S p (f p) := by
  classical
  obtain ⟨R,L,fr,fl,de,M,pc,i,j,_,ok⟩ := Universal.exists_pair
  let α := Option (Restarts.Cell R)
  let σ := Sweep.Control (Restarts.Cell R) L
  letI : Fintype (Restarts.Cell R) := by unfold Restarts.Cell; infer_instance
  letI : DecidableEq (Restarts.Cell R) := Classical.typeDecidableEq _
  letI : Fintype (Sweep.Local (Restarts.Cell R)) := by unfold Sweep.Local; infer_instance
  letI : Fintype σ := by unfold σ Sweep.Control; infer_instance
  letI : Nonempty σ := ⟨.inl pc⟩
  obtain ⟨m,k,e,blank,hk,km,marks⟩ := StackCode.exists_codec (none : α) (signal M)
  obtain ⟨N,a,C,hC,prob,hd,tape⟩ :=
    Iteration.tape_iteration e (prog M pc i j) (show m+1 < m+2 by omega) hk km (signal M) marks
  rw [blank] at tape
  obtain ⟨_,U,rows⟩ := combine N a prob C hC _ (Rat.cast_pos.mpr hd)
  refine ⟨⟨N,a,C+2,U⟩,_,prob,by change 2 ≤ C+2; omega,payload_pr pc i e (m+2),?_⟩
  intro p
  obtain ⟨pos,eq⟩ := payload_eq pc i e (show 0 < m+2 by omega) p
  obtain ⟨cube,_,enc⟩ := tape (beginTape pc i p)
  rw [← eq] at cube enc
  obtain ⟨_,_,z,q,r⟩ := rows _ cube _ enc
  have no := never M pc i j ok p
  have fin := finite M pc i j ok p
  refine ⟨pos,cube,?_⟩
  rintro D (rfl|rfl|rfl)
  · exact of_events z no fin
  · exact of_events q no fin
  · exact of_events r no fin

end SLC.OutputRows
