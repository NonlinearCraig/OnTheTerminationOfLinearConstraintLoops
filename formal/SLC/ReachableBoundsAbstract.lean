import SLC.Consequences

/-!
# Consequences of Σ₂ hardness for reachable rankings

The domain of inputs can itself be the parameter type of a family on
which every execution from the prescribed initial set terminates. No
algorithm deciding this promise is needed. Hardness of that family is
an explicit premise, separate from the enumeration arguments below.
-/

namespace SLC.ReachableBounds

open Consequences

variable {α β : Type} [Primcodable α] [Primcodable β]

omit [Primcodable β] in
private theorem common_bound (L : List β) (bad : β → ℕ → Prop)
    (h : ∀ b ∈ L, ∃ j, bad b j) : ∃ n, ∀ b ∈ L, ∃ j ∈ List.range n, bad b j := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons b l ih =>
    obtain ⟨j,hj⟩ := h b (List.mem_cons_self ..)
    obtain ⟨n,hn⟩ := ih (fun a ha => h a (List.mem_cons_of_mem b ha))
    refine ⟨n+j+1,fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | he
    · exact ⟨j,List.mem_range.mpr (by omega),hj⟩
    · obtain ⟨i,hi,e⟩ := hn a he
      exact ⟨i,List.mem_range.mpr ((List.mem_range.mp hi).trans_le (by omega)),e⟩

/-- One finite witness bound suffices for simultaneous rejection of
every entry of a computably generated list, including the empty list. -/
theorem re_all_list {bad : α × β → Prop} (hb : REPred bad)
    {L : α → List β} (hl : Computable L) :
    REPred fun x => ∀ b ∈ L x, bad (x,b) := by
  obtain ⟨test,pr,spec⟩ := primitive_checker hb
  have one : PrimrecRel fun n p => test (p,n) := pr.comp (Primrec.snd.pair Primrec.fst)
  have two : PrimrecRel fun b (z : α × ℕ) => ∃ n ∈ List.range z.2, test ((z.1,b),n) :=
    one.exists_mem_list.comp (Primrec.list_range.comp (Primrec.snd.comp Primrec.snd))
      ((Primrec.fst.comp Primrec.snd).pair Primrec.fst)
  have all : PrimrecPred fun z : List β × (α × ℕ) =>
      ∀ b ∈ z.1, ∃ n ∈ List.range z.2.2, test ((z.2.1,b),n) := two.forall_mem_list
  obtain ⟨f,hf,eq⟩ := ComputablePred.computable_iff.mp all.computablePred
  have total : ComputablePred fun z : α × ℕ =>
      ∀ b ∈ L z.1, ∃ n ∈ List.range z.2, test ((z.1,b),n) :=
    ComputablePred.computable_iff.mpr ⟨_,hf.comp ((hl.comp Computable.fst).pair Computable.id),
      funext fun z => congrFun eq (L z.1,z)⟩
  apply Checks.recognizable _ total
  intro x
  constructor
  · exact fun h => common_bound (L x) (fun b n => test ((x,b),n))
      (fun b hm => (spec _).mp (h b hm))
  · rintro ⟨n,h⟩ b hm
    obtain ⟨j,_,hj⟩ := h b hm
    exact (spec _).mpr ⟨j,hj⟩

variable {P : α → Prop} {valid : α × β → Prop}

/-- A computable shortlist always misses every valid candidate on
some positive input. Rejection may use an unbounded bad-prefix search. -/
theorem no_shortlist (hard : Family.SigmaComplete P) (spec : Checks P valid)
    (bad : REPred fun z => ¬valid z) {L : α → List β} (hl : Computable L) :
    ∃ x, P x ∧ ∀ b ∈ L x, ¬valid (x,b) := by
  by_contra missed
  apply (neither_re_of_complete hard).2
  apply (re_all_list bad hl).of_eq
  intro x
  exact ⟨fun h hp => missed ⟨x,hp,h⟩,fun hn b _ hv => hn ((spec x).mpr ⟨b,hv⟩)⟩

/-- Corollary 60 under the synthesis hardness premise. The enumeration
can depend on the input, e.g. on its dimension. It need only include
all candidates of bit size at most the specified limit. -/
theorem noheight (hard : Family.SigmaComplete P) (spec : Checks P valid)
    (bad : REPred fun z => ¬valid z)
    (size : α → β → ℕ) {enumerate : α × ℕ → List β} (he : Computable enumerate)
    (covers : ∀ x b n, size x b ≤ n → b ∈ enumerate (x,n))
    {length : α → ℕ} (hl : Computable length) {bound : ℕ → ℕ} (hb : Computable bound) :
    ∃ x, P x ∧ ∀ b, valid (x,b) → bound (length x) < size x b := by
  obtain ⟨x,hx,fail⟩ := no_shortlist hard spec bad
    (he.comp (Computable.id.pair (hb.comp hl)))
  exact ⟨x,hx,fun b hv => lt_of_not_ge fun h => fail b (covers x b _ h) hv⟩

/-- Corollary 61 under the synthesis hardness premise. Even a checker
that need only halt on accepted certificates misses a positive input. -/
theorem effective (hard : Family.SigmaComplete P) (hc : REPred valid)
    (sound : ∀ x b, valid (x,b) → P x) : ∃ x, P x ∧ ∀ b, ¬valid (x,b) :=
  incomplete (fun h => (neither_re_of_complete hard).1 (certifiable_iff.mp h)) hc sound

theorem no_checker (hard : Family.SigmaComplete P) : ¬ Certifiable P :=
  fun h => (neither_re_of_complete hard).1 (certifiable_iff.mp h)

end SLC.ReachableBounds
