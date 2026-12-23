import SLC.DepthUpperPR

/-!
# Corollary 16, membership on arbitrary input systems

The argument stays at level two throughout. It quantifies over all
encoded edges of a proposed ranking, so it does not depend on a separate
decision procedure for ranking existence.
-/

namespace SLC.DepthUpper

open SLC.Coding (Input NT Pi2 system)
open SLC.Ranking (HasDepth)
open Primrec

theorem depth_membership :
    Source.Sigma2 fun p : Input => HasDepth (system p).Step :=
  ⟨_,test_pr.computablePred,test_iff⟩

/-- One witness is enough in a disjunction. The independent universal
challenges are paired so failure on both sides is observable together. -/
theorem union {α : Type} [Primcodable α] {P Q : α → Prop}
    (l : Source.Sigma2 P) (r : Source.Sigma2 Q) :
    Source.Sigma2 fun a => P a ∨ Q a := by
  obtain ⟨L,hl,hL⟩ := l
  obtain ⟨R,hr,hR⟩ := r
  refine ⟨fun a => L (a.1,a.2.unpair.1) ∨ R (a.1,a.2.unpair.2),?_,fun x => ?_⟩
  · have pick := Computable.unpair.comp (Computable.snd (α := α × ℕ))
    obtain ⟨f,hf,rfl⟩ := ComputablePred.computable_iff.mp hl
    obtain ⟨g,hg,rfl⟩ := ComputablePred.computable_iff.mp hr
    have yes := hf.comp (Computable.fst.pair (Computable.fst.comp pick))
    have alt := hg.comp (Computable.fst.pair (Computable.snd.comp pick))
    refine ComputablePred.computable_iff.mpr ⟨_,Primrec.or.to_comp.comp yes alt,?_⟩
    funext a
    exact (Bool.or_eq_true _ _).symm
  · dsimp only
    rw [hL,hR]
    constructor
    · rintro (⟨a,ha⟩ | ⟨b,hb⟩)
      · exact ⟨a,fun j => .inl (ha _)⟩
      · exact ⟨b,fun j => .inr (hb _)⟩
    · rintro ⟨w,h⟩
      by_cases left : ∀ j, L ((x,w),j)
      · exact .inl ⟨w,left⟩
      · obtain ⟨i,failed⟩ := not_forall.mp left
        refine .inr ⟨w,fun j => ?_⟩
        have choice := h (Nat.pair i j)
        rw [Nat.unpair_pair] at choice
        exact choice.resolve_left failed

theorem upper :
    Pi2 (fun z : Input => ¬ NT z ∧ ¬ HasDepth (system z).Step) := by
  unfold Pi2
  simpa only [not_and_or,not_not] using union Coding.uniform_upper depth_membership

end SLC.DepthUpper
