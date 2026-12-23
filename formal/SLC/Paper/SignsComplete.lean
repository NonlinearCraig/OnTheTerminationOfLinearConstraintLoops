import SLC.Paper.Signs
import SLC.Paper.Gordan

/-! Lemma 20 of the 54-page edition, over any linearly ordered field.
Specializing to ℚ gives rational coefficients for rational input.
-/

namespace SLC.Paper.Signs

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A sequence formulation suitable for successive uses in Theorem 19.
Only input indices less than 3m−2 affect the stated output. -/
theorem filter (m : ℕ) (hm : 2 ≤ m) (s : ℕ → K) :
    ∃ c : Fin (2*m-1) → K, c ⟨0, by omega⟩ = 1 ∧ (∀ j, 0 ≤ c j) ∧
      Signed m (fun i => ∑ j, c j * s (i+j.val)) :=
  filter_of_alternative m hm s SLC.Paper.gordan

/-- Finite convolution with the input and output lengths of Lemma 20. -/
def filtered {m : ℕ} (s : Fin (3*m-2) → K) (c : Fin (2*m-1) → K) (i : Fin m) : K :=
  ∑ j, c j * s ⟨i.val + j.val, by omega⟩

/-- Lemma 20. A normalized nonnegative filter leaves a strict prefix of one
sign followed by zeros, with zero allowed as the length of either part. -/
theorem lemma20 (m : ℕ) (hm : 2 ≤ m) (s : Fin (3*m-2) → K) :
    ∃ c : Fin (2*m-1) → K, c ⟨0, by omega⟩ = 1 ∧ (∀ j, 0 ≤ c j) ∧
      ∃ p ≤ m, ((∀ i : Fin m, i.val < p → 0 < filtered s c i) ∨
        (∀ i : Fin m, i.val < p → filtered s c i < 0)) ∧
        ∀ i : Fin m, p ≤ i.val → filtered s c i = 0 := by
  let a (k : ℕ) := if h : k < 3*m-2 then s ⟨k,h⟩ else 0
  obtain ⟨c,h0,hn,σ,hσ,p,hp,strict,zero⟩ := filter m hm a
  have eval (i : Fin m) : filtered s c i = ∑ j, c j * a (i.val+j.val) := by
    apply Finset.sum_congr rfl
    intro j _
    simp only [a,dif_pos (show i.val+j.val < 3*m-2 by omega)]
  refine ⟨c,h0,hn,p,hp,?_,fun i hi => ?_⟩
  · rcases hσ with rfl | rfl
    · left
      intro i hi
      rw [eval]
      simpa only [one_mul] using strict i.val hi
    · right
      intro i hi
      rw [eval]
      simpa only [neg_one_mul, neg_pos] using strict i.val hi
  · rw [eval]
    exact zero _ hi i.isLt

end SLC.Paper.Signs
