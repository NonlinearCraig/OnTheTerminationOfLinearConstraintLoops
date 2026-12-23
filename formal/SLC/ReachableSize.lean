import SLC.ReachableBounds

/-!
# A binary code bound on the integer family

Here the bit length counts the whole paired natural code of the single
rational affine candidate, using one bit for zero. The only hardness
premise is a reduction to the selected computable family.
-/

namespace SLC.ReachableBounds

variable {α : Type} [Primcodable α] {f : α → Instance}

/-- In particular, the rejection assumption can be discharged on every
computable family of integer instances, with a supplied single phase. -/
theorem reject_one (hf : Computable f) :
    REPred fun z : α × ℕ => ¬Verified (f z.1) 0 (unpackTuple z.2) := by
  have unpack : Primrec unpackTuple :=
    (Primrec.fst.comp Primrec.unpair).pair (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  exact Consequences.re_preimage
    ⟨fun z => ((f z.1,0),unpackTuple z.2),
      ((hf.comp Computable.fst).pair (Computable.const 0)).pair
        (unpack.to_comp.comp Computable.snd),fun _ => Iff.rfl⟩ bad_prefix_re

theorem integer_noheight (hf : Computable f)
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

end SLC.ReachableBounds
