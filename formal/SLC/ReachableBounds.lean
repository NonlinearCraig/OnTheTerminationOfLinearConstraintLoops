import SLC.ReachableBoundsPR

/-!
# Theorem 56, upper bounds over the integers

The time and complete finite path are paired into one challenge.
Verification has a universal natural-number quantifier. Synthesis adds
one existential quantifier containing the rational tuple and its length.
Corollaries 60 and 61 are conditional on synthesis hardness, unlike
the upper bounds proved here.
-/

namespace SLC.ReachableBounds

open Ranking (Affine Multiphase HasDepth)
open Consequences
open Primrec

abbrev Query := (Instance × ℕ) × Candidate

def test (q : Query) (n : ℕ) :=
  prefixTest q.1.1 q.1.2 q.2 n.unpair.1 n.unpair.2

theorem test_pr : PrimrecPred fun z : Query × ℕ => test z.1 z.2 :=
  prefix_pr (fst.comp (fst.comp fst)) (snd.comp (fst.comp fst)) (snd.comp fst)
    (fst.comp (unpair.comp snd)) (snd.comp (unpair.comp snd))

theorem test_iff (q : Query) :
    Verified q.1.1 q.1.2 q.2 ↔ ∀ n, test q n := by
  rw [verified_iff]
  exact ⟨fun h _ => h _ _,fun h j w => by simpa [test] using h (Nat.pair j w)⟩

theorem verification_pi1 :
    ∃ R : Query × ℕ → Prop, PrimrecPred R ∧
      ∀ q, Verified q.1.1 q.1.2 q.2 ↔ ∀ n, R (q,n) :=
  ⟨_,test_pr,test_iff⟩

theorem bad_prefix_re : REPred fun q : Query => ¬Verified q.1.1 q.1.2 q.2 := by
  apply Checks.recognizable _ test_pr.not.computablePred
  intro q
  dsimp only
  rw [test_iff q,not_forall]

/-- Exactly k+1 slots. The tuple may use fewer active phases. -/
def AtDepth (z : Instance) (k : ℕ) :=
  ∃ f : Fin (k+1) → Affine z.1.1, Multiphase (Edge z) fun i => (f i).eval

theorem candidate_iff (z : Instance) (k : ℕ) :
    AtDepth z k ↔ ∃ c, Verified z k c := by
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨c,hc⟩ := represent f
    refine ⟨c,fun x y e => ?_⟩
    simp only [hc]
    exact h x y e
  · exact fun ⟨_,h⟩ => ⟨_,h⟩

/-- Positive input depth d is encoded by d−1. -/
def AtMost (z : Instance) (n : ℕ) := ∃ k ≤ n, AtDepth z k

def unpackTuple (w : ℕ) : Candidate := (w.unpair.1,w.unpair.2.unpair)

private theorem tuple_pr : Primrec unpackTuple := (fst.comp unpair).pair (unpair.comp (snd.comp unpair))

theorem atDepth_iff (z : Instance) (k : ℕ) :
    AtDepth z k ↔ ∃ w, ∀ n, test ((z,k),unpackTuple w) n := by
  rw [candidate_iff]
  constructor
  · rintro ⟨⟨a,b,N⟩,h⟩
    refine ⟨Nat.pair a (Nat.pair b N),?_⟩
    apply (test_iff _).mp
    simpa [unpackTuple]
  · exact fun ⟨w,h⟩ => ⟨_,(test_iff _).mpr h⟩

theorem depth_upper : Source.Sigma2 fun q : Instance × ℕ => AtDepth q.1 q.2 := by
  refine ⟨fun z => test (z.1.1,unpackTuple z.1.2) z.2,?_,fun q => atDepth_iff q.1 q.2⟩
  exact (test_pr.comp (((fst.comp fst).pair (tuple_pr.comp (snd.comp fst))).pair snd)).computablePred

theorem bounded_upper : Source.Sigma2 fun q : Instance × ℕ => AtMost q.1 q.2 := by
  refine ⟨fun z => z.1.2.unpair.1 ≤ z.1.1.2 ∧
    test ((z.1.1.1,z.1.2.unpair.1),unpackTuple z.1.2.unpair.2) z.2,?_,fun q => ?_⟩
  · have data : Primrec fun z : ((Instance × ℕ) × ℕ) × ℕ => z.1.2.unpair :=
      unpair.comp (snd.comp fst)
    have code := fst.comp (fst.comp (fst (β := ℕ) (α := (Instance × ℕ) × ℕ)))
    exact ((nat_le.comp (fst.comp data) (snd.comp (fst.comp fst))).and
      (test_pr.comp (((code.pair (fst.comp data)).pair (tuple_pr.comp (snd.comp data))).pair
        snd))).computablePred
  · constructor
    · rintro ⟨k,hk,h⟩
      obtain ⟨w,hw⟩ := (atDepth_iff _ _).mp h
      exact ⟨Nat.pair k w,fun n => by simpa using And.intro hk (hw n)⟩
    · rintro ⟨w,h⟩
      exact ⟨w.unpair.1,(h 0).1,(atDepth_iff q.1 w.unpair.1).mpr
        ⟨w.unpair.2,fun n => (h n).2⟩⟩

theorem fixed_upper (k : ℕ) : Source.Sigma2 fun z => AtMost z k :=
  Source.Sigma2.preimage bounded_upper
    ⟨fun z => (z,k),Computable.id.pair (Computable.const k),fun _ => Iff.rfl⟩

theorem finite_upper : Source.Sigma2 fun z => HasDepth (Edge z) := by
  refine ⟨fun z => test ((z.1.1,z.1.2.unpair.1),unpackTuple z.1.2.unpair.2) z.2,
    ?_,fun z => ?_⟩
  · have data : Primrec fun z : (Instance × ℕ) × ℕ => z.1.2.unpair :=
      unpair.comp (snd.comp fst)
    exact (test_pr.comp ((((fst.comp fst).pair (fst.comp data)).pair
      (tuple_pr.comp (snd.comp data))).pair snd)).computablePred
  · constructor
    · rintro ⟨k,h⟩
      obtain ⟨w,hw⟩ := (atDepth_iff z k).mp h
      exact ⟨Nat.pair k w,fun n => by simpa using hw n⟩
    · rintro ⟨w,h⟩
      exact ⟨w.unpair.1,(atDepth_iff z w.unpair.1).mpr ⟨w.unpair.2,h⟩⟩

end SLC.ReachableBounds
