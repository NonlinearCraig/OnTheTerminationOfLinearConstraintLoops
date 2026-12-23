import SLC.Paper.MarkovTest
import SLC.Paper.AffineThreshold

/-! # The guard and update of Theorem 51 as a deterministic affine instance -/

namespace SLC.Markov
open Matrix AffineThreshold
noncomputable section

variable {m n : ℕ} {K : Type} [Field K]
  (P : Matrix (Fin n) (Fin n) K) (p : Fin n → K) (a b : Fin m → Fin n) (N : ℕ)

/-- One coordinate for each column of the two registers and one for each clock. -/
def coordinates : Coordinates K (State m n K) (Fin m ⊕ Fin n ⊕ Bool) where
  read
    | .inl i => ⟨⟨fun z => z.1 i, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    | .inr (.inl i) => ⟨⟨fun z => z.2.1 i, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    | .inr (.inr false) => ⟨⟨fun z => z.2.2.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    | .inr (.inr true) => ⟨⟨fun z => z.2.2.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  eq _ _ h := Prod.ext (funext fun i => h (.inl i)) (Prod.ext
    (funext fun i => h (.inr (.inl i))) (Prod.ext (h (.inr (.inr false))) (h (.inr (.inr true)))))

def linearUpdate : State m n K →ₗ[K] State m n K where
  toFun := update P
  map_add' x y := by
    simp only [update, Prod.fst_add, Prod.snd_add, mulVec_add, Prod.mk_add_mk]
    rw [add_add_add_comm x.2.2.2]
  map_smul' c x := by
    simp only [update, Prod.smul_fst, Prod.smul_snd, mulVec_smul, RingHom.id_apply,
      smul_add, Prod.smul_mk]

private def dev (i : Fin n) : State m n K →ₗ[K] K where
  toFun z := z.2.1 i - ((H a b)ᵀ *ᵥ z.1) i
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, mulVec_add, Pi.add_apply]
    ring
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, mulVec_smul, Pi.smul_apply, RingHom.id_apply, smul_sub]

private def test : State m n K →ₗ[K] K where
  toFun z := z.2.1 ⬝ᵥ p
  map_add' x y := add_dotProduct x.2.1 y.2.1 p
  map_smul' c x := smul_dotProduct c x.2.1 p

abbrev TestRows (n : ℕ) := (Bool × Bool) ⊕ (Fin n × Bool)

private def s : State m n K →ₗ[K] K := coordinates.read (.inr (.inr false))
private def t : State m n K →ₗ[K] K := coordinates.read (.inr (.inr true))

/-- Four global inequalities and two rows per coordinate of the register. -/
def loop : Loop K (State m n K) (TestRows n) where
  G
    | .inl (false, false) => s
    | .inl (false, true) => t
    | .inl (true, false) => (N : K) • s - t
    | .inl (true, true) => test p
    | .inr (i, false) => t - dev a b i
    | .inr (i, true) => t + dev a b i
  b
    | .inl (false, false) | .inl (true, true) => 1
    | _ => 0
  F := linearUpdate P
  u := 0

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem edge_eq : (loop P p a b N).Edge = Step P p a b N := by
  funext z w
  apply propext
  rw [Loop.edge_iff, Step]
  change (_ ∧ w = update P z + 0) ↔ _
  rw [add_zero]
  apply and_congr_left
  intro _
  constructor
  · intro h
    refine ⟨h (.inl (false, false)), h (.inl (false, true)), ?_, ?_, h (.inl (true, true))⟩
    · exact sub_nonneg.mp (h (.inl (true, false)))
    · intro i
      apply abs_le.mpr
      have lo : 0 ≤ z.2.2.2 + (z.2.1 i - ((H a b)ᵀ *ᵥ z.1) i) := h (.inr (i, true))
      exact ⟨neg_le_iff_add_nonneg'.mpr lo, sub_nonneg.mp (h (.inr (i, false)))⟩
  · rintro g (⟨_|_, _|_⟩ | ⟨i, _|_⟩)
    · exact g.scale
    · exact g.lower
    · exact sub_nonneg.mpr g.upper
    · exact g.sep
    · exact sub_nonneg.mpr (abs_le.mp (g.init i)).2
    · exact neg_le_iff_add_nonneg'.mp (abs_le.mp (g.init i)).1

/-- Theorem 51 stated with the threshold predicate used for Theorem 50. -/
theorem hit_iff_time : Hit P p a b N ↔ (loop P p a b N).Time N := by
  rw [Loop.time_iff, edge_eq]
  constructor
  · exact fun hit _ path => of_path P p a b N path hit
  · intro no
    by_contra miss
    obtain ⟨z, path⟩ := path_of_miss P p a b N miss
    exact no z path

end
end SLC.Markov
