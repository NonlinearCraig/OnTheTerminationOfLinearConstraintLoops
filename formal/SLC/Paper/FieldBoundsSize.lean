import SLC.Paper.FieldBounds
import SLC.ReachableSize

/-!
# Corollaries 60 and 61 over both fields, conditional on coding hardness

Apply the same binary shortlist argument as in ReachableSize to the
new rational-prefix test. The reduction hypothesis is left explicit.
-/
namespace SLC.FieldBounds
open ReachableBounds (Instance noheight effective)

variable {α : Type} [Primcodable α] {f : α → Instance}

/-- In particular, the rejection assumption can be discharged on every
computable family of field instances, with a supplied single phase. -/
theorem reject_one (hf : Computable f) :
    REPred fun z : α × ℕ => ¬Verified (f z.1) 0 (unpackTuple z.2) := by
  have unpack : Primrec unpackTuple :=
    (Primrec.fst.comp Primrec.unpair).pair (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  exact Consequences.re_preimage
    ⟨fun z => ((f z.1,0),unpackTuple z.2),
      ((hf.comp Computable.fst).pair (Computable.const 0)).pair
        (unpack.to_comp.comp Computable.snd),fun _ => Iff.rfl⟩ bad_prefix_re

theorem field_noheight (hf : Computable f)
    (hard : Source.SomeDivergence ≤₀ fun x => AtDepth (f x) 0)
    {length : α → ℕ} (hl : Computable length) {bound : ℕ → ℕ} (hb : Computable bound) :
    ∃ x, AtDepth (f x) 0 ∧
      ∀ w, Verified (f x) 0 (unpackTuple w) → bound (length x) < w.log2 + 1 := by
  have complete : Family.SigmaComplete fun x => AtDepth (f x) 0 :=
    ⟨Source.Sigma2.preimage depth_upper
      ⟨fun x => (f x,0),hf.pair (Computable.const 0),fun _ => Iff.rfl⟩,
      fun h => (Source.hardness h).trans hard⟩
  have spec : Consequences.Checks (fun x => AtDepth (f x) 0)
      (fun z : α × ℕ => Verified (f z.1) 0 (unpackTuple z.2)) := by
    intro x
    dsimp only
    rw [atDepth_iff]
    exact exists_congr fun w => (test_iff ((f x,0),unpackTuple w)).symm
  have pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have finite : Primrec fun z : α × ℕ => List.range (2 ^ z.2) :=
    Primrec.list_range.comp (pow.comp (Primrec.const 2) Primrec.snd)
  refine noheight complete spec (reject_one hf) (fun _ w => w.log2+1)
    finite.to_comp ?_ hl hb
  exact fun _ w _ h => List.mem_range.mpr
    (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) h))


theorem real_noheight (hf : Computable f)
    (hard : Source.SomeDivergence ≤₀ fun x => AtDepthReal (f x) 0)
    {length : α → ℕ} (hl : Computable length) {bound : ℕ → ℕ} (hb : Computable bound) :
    ∃ x, AtDepthReal (f x) 0 ∧
      ∀ w, VerifiedReal (f x) 0 (unpackTuple w) → bound (length x) < w.log2 + 1 := by
  simp_rw [← depth_fields] at hard
  simp_rw [← depth_fields,← fields]
  exact field_noheight hf hard hl hb

theorem incomplete {β : Type} [Primcodable β] {valid : α × β → Prop} (hf : Computable f)
    (hard : Source.SomeDivergence ≤₀ fun x => AtDepth (f x) 0)
    (hc : REPred valid) (sound : ∀ x b, valid (x,b) → AtDepthReal (f x) 0) :
    ∃ x, AtDepth (f x) 0 ∧ AtDepthReal (f x) 0 ∧ ∀ b, ¬valid (x,b) := by
  have complete : Family.SigmaComplete fun x => AtDepth (f x) 0 :=
    ⟨Source.Sigma2.preimage depth_upper
      ⟨fun x => (f x,0),hf.pair (Computable.const 0),fun _ => Iff.rfl⟩,
      fun h => (Source.hardness h).trans hard⟩
  obtain ⟨x,p,h⟩ := effective complete hc
    (fun x b e => (depth_fields _ _).mpr (sound x b e))
  exact ⟨x,p,(depth_fields _ _).mp p,h⟩

end SLC.FieldBounds

