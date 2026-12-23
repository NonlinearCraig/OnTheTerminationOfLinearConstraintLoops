import SLC.Paper.FieldBoundsPR

/-!
# Theorem 56 upper bounds on both fields

Input matrices and right sides use integer rows, as obtained by positive
row scaling. The natural number k denotes positive depth k+1. Allow
arbitrary rational coefficients on the real reachable set as in the paper.
The quantifier bookkeeping follows SLC.ReachableBounds.
-/

namespace SLC.FieldBounds

open Chain Transfer Reachable
open ReachableBounds (Instance Candidate)
open Consequences Primrec

abbrev Query := (Instance × ℕ) × Candidate

def test (q : Query) (n : ℕ) :=
  prefixTest q.1.1 q.1.2 q.2 n.unpair.1 n.unpair.2.unpair.1 n.unpair.2.unpair.2

theorem test_pr : PrimrecPred fun z : Query × ℕ => test z.1 z.2 :=
  prefix_pr (fst.comp (fst.comp fst)) (snd.comp (fst.comp fst)) (snd.comp fst)
    (fst.comp (unpair.comp snd)) (fst.comp (unpair.comp (snd.comp (unpair.comp snd))))
    (snd.comp (unpair.comp (snd.comp (unpair.comp snd))))

theorem test_iff (q : Query) :
    Verified q.1.1 q.1.2 q.2 ↔ ∀ n, test q n := by
  rw [verified_iff]
  exact ⟨fun h _ => h _ _ _,fun h j a w => by
    simpa [test] using h (Nat.pair j (Nat.pair a w))⟩

theorem verification_pi1 :
    ∃ R : Query × ℕ → Prop, PrimrecPred R ∧
      ∀ q, Verified q.1.1 q.1.2 q.2 ↔ ∀ n, R (q,n) :=
  ⟨_,test_pr,test_iff⟩

theorem bad_prefix_re : REPred fun q : Query => ¬Verified q.1.1 q.1.2 q.2 := by
  apply Checks.recognizable _ test_pr.not.computablePred
  intro q
  dsimp only
  rw [test_iff q,not_forall]

theorem real_verification_pi1 :
    ∃ R : Query × ℕ → Prop, PrimrecPred R ∧
      ∀ q, VerifiedReal q.1.1 q.1.2 q.2 ↔ ∀ n, R (q,n) :=
  ⟨_,test_pr,fun q => (fields _ _ _).symm.trans (test_iff q)⟩

def AtDepth (z : Instance) (k : ℕ) :=
  ∃ a b, Rank (data z).reach (k+1) (ratRows a) b

def AtDepthReal (z : Instance) (k : ℕ) :=
  ∃ a b, Rank (data z).real.reach (k+1) (realRows a) (realRhs b)

theorem depth_fields (z : Instance) (k : ℕ) : AtDepth z k ↔ AtDepthReal z k :=
  exists_congr fun a => exists_congr fun b => (data z).rank_iff _ a b

theorem candidate_iff (z : Instance) (k : ℕ) :
    AtDepth z k ↔ ∃ c, Verified z k c := by
  constructor
  · rintro ⟨a,b,h⟩
    obtain ⟨c,hc⟩ := represent k a b
    refine ⟨c,fun x y e => ?_⟩
    obtain ⟨i,hi,on,off,drop⟩ := h _ _ e
    refine ⟨i,hi,?_,fun j hj => ?_,fun j hj => ?_⟩
    · unfold ratRows
      rw [(hc i hi).1,(hc i hi).2]
      exact on
    · unfold ratRows
      rw [(hc j (hj.trans hi)).1,(hc j (hj.trans hi)).2]
      exact off j hj
    · unfold ratRows
      rw [(hc j (hj.trans_lt hi)).1]
      exact drop j hj
  · exact fun ⟨_,h⟩ => ⟨_,_,h⟩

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

theorem finite_upper : Source.Sigma2 fun z => ∃ k, AtDepth z k := by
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

theorem real_depth_upper : Source.Sigma2 fun q : Instance × ℕ => AtDepthReal q.1 q.2 := by
  simp_rw [← depth_fields]
  exact depth_upper

theorem real_bounded_upper : Source.Sigma2 fun q : Instance × ℕ =>
    ∃ k ≤ q.2, AtDepthReal q.1 k := by
  simp_rw [← depth_fields]
  exact bounded_upper

theorem real_fixed_upper (k : ℕ) :
    Source.Sigma2 fun z => ∃ j ≤ k, AtDepthReal z j := by
  simp_rw [← depth_fields]
  exact fixed_upper k

theorem real_finite_upper : Source.Sigma2 fun z => ∃ k, AtDepthReal z k := by
  simp_rw [← depth_fields]
  exact finite_upper

end SLC.FieldBounds

