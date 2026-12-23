import SLC.Routes.OutputRows
import SLC.Routes.OutputSource

/-! # Theorem 56 on a single fixed family

The three completeness statements concern the natural-number
parameterization. The uniform reductions below instead produce the
actual numerator and denominator of the changing rational coefficient.
One reduction works simultaneously over all three domains and at every
positive depth. All image instances terminate from the prescribed start.
-/

namespace SLC.OutputRows
open OutputMachine OutputRank Bellman SingleStart

structure Classification (E : ℕ → Edge) : Prop where
  clock_failure : Conditional.REComplete (fun p => ¬ Verify (E p))
  fixed : ∀ d, 0 < d → Family.SigmaComplete (fun p => AtDepth (E p) d)
  input : Family.SigmaComplete (fun x : ℕ × ℕ => AtDepth (E x.1) (x.2+1))
  finite : Family.SigmaComplete (fun p => SomeDepth (E p))

theorem classify {E : ℕ → Edge} (r : ∀ p, Realizes p (E p)) : Classification E := by
  have check : (fun p => ¬ Verify (E p)) = (fun p => ¬ Source.Diverges p 0) :=
    funext fun p => propext (not_congr (r p).check)
  have finite : (fun p => SomeDepth (E p)) = Source.SomeDivergence :=
    funext fun p => propext (r p).unbounded
  refine ⟨check.symm ▸ OutputSource.convergence,?_,?_,finite.symm ▸ OutputSource.synthesis⟩
  · intro d hd
    have eq : (fun p => AtDepth (E p) d) = Source.SomeDivergence :=
      funext fun p => propext ((r p).fixed d hd)
    rw [eq]
    exact OutputSource.synthesis
  · have f : (fun x : ℕ × ℕ => AtDepth (E x.1) (x.2+1)) ≤₀ Source.SomeDivergence :=
      ⟨_,Computable.fst,fun x => (r x.1).fixed _ (Nat.succ_pos _)⟩
    have g : Source.SomeDivergence ≤₀ (fun x : ℕ × ℕ => AtDepth (E x.1) (x.2+1)) :=
      ⟨fun p => (p,0),Computable.id.pair (Computable.const 0),
        fun p => ((r p).fixed 1 (by decide)).symm⟩
    exact ⟨Source.membership.preimage f,fun q => (Source.hardness q).trans g⟩

def Good (S : Template) (z : Fraction) : Prop :=
  0 < z.2 ∧ Cube (vector z) ∧ ∀ D, Domain D →
    ∀ w : ℕ → Point 4, (w 0).2 = 0 → ¬ ∀ t, S.edge D z (w t) (w (t+1))

theorem Instance.good {S : Template} {z : Fraction} {p : ℕ} (h : Instance S p z) : Good S z :=
  ⟨h.positive,h.cube,fun D d => (h.correct D d).terminates⟩

structure Reductions (S : Template) : Prop where
  verify : ∀ {α : Type} [Primcodable α] {P : α → Prop}, (REPred fun x => ¬P x) →
    ∃ f : α → Fraction, Computable f ∧ ∀ x, Good S (f x) ∧
      ∀ D, Domain D → (P x ↔ Verify (S.edge D (f x)))
  synthesize : ∀ {α : Type} [Primcodable α] {P : α → Prop}, Source.Sigma2 P →
    ∃ f : α → Fraction, Computable f ∧ ∀ x, Good S (f x) ∧ ∀ D, Domain D →
      (P x ↔ SomeDepth (S.edge D (f x))) ∧
      ∀ d, 0 < d → (P x ↔ AtDepth (S.edge D (f x)) d)

theorem reductions {S : Template} {f : ℕ → Fraction} (pr : Primrec f)
    (h : ∀ p, Instance S p (f p)) : Reductions S := by
  constructor
  · intro α inst P q
    obtain ⟨g,c,r⟩ := OutputSource.verification q
    refine ⟨_,pr.to_comp.comp c,fun x => ⟨(h (g x)).good,fun D d => ?_⟩⟩
    exact (r x).trans ((h (g x)).correct D d).check.symm
  · intro α inst P q
    obtain ⟨g,c,r⟩ := Source.hardness q
    refine ⟨_,pr.to_comp.comp c,fun x => ⟨(h (g x)).good,fun D d => ?_⟩⟩
    have e := (h (g x)).correct D d
    exact ⟨(r x).trans e.unbounded.symm,fun k hk => (r x).trans (e.fixed k hk).symm⟩

theorem theorem56_family :
    ∃ (S : Template) (f : ℕ → Fraction), Prob S.readout ∧ 2 ≤ S.base ∧
      Primrec f ∧ (∀ p, Instance S p (f p)) ∧ Reductions S ∧
      ∀ D, Domain D → Classification (fun p => S.edge D (f p)) := by
  obtain ⟨S,f,b,u,pr,h⟩ := fixed_rows
  exact ⟨S,f,b,u,pr,h,reductions pr h,fun D d => classify (fun p => (h p).correct D d)⟩

end SLC.OutputRows
