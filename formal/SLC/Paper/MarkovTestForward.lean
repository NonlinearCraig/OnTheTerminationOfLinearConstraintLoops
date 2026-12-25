import SLC.Paper.MarkovTestAffine
import SLC.Paper.MarkovTestBits
import SLC.Paper.AffineThresholdScale

/-!
# From pair equality to the two affine thresholds

In the coordinate basis every guard and update coefficient is copied from
the input or belongs to the short list 0, 1, -1, N.
-/

namespace SLC.Markov
open Matrix AffineThreshold

variable {n m : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (P : Matrix (Fin n) (Fin n) K) (p : Fin n → K) (a b : Fin m → Fin n) (N : ℕ)

/-- Both thresholds with the same positive binary parameter. -/
theorem hit_thresholds (hN : 1 ≤ N) :
    (Hit P p a b N ↔ (loop P p a b N).Time N) ∧
    (Hit P p a b N ↔ ((loop P p a b N).toDepth N).Depth N) ∧
    ((loop P p a b N).toDepth N).DepthGap N := by
  have h := hit_iff_time P p a b N
  exact ⟨h, h.trans ((loop P p a b N).toDepth_iff coordinates hN).symm,
    (loop P p a b N).toDepth_gap coordinates N⟩

abbrev Axis (m n : ℕ) := Fin m ⊕ Fin n ⊕ Bool

theorem size_forward (m n : ℕ) :
    Fintype.card (Axis m n) = m+n+2 ∧ Fintype.card (TestRows n) = 4+2*n := by
  simp [Axis, TestRows, add_assoc, mul_comm]

noncomputable section
def basis : Axis m n → State m n ℚ
  | .inl i => (Pi.single i 1, 0, 0, 0)
  | .inr (.inl i) => (0, Pi.single i 1, 0, 0)
  | .inr (.inr false) => (0, 0, 1, 0)
  | .inr (.inr true) => (0, 0, 0, 1)

theorem basis_read (i j : Axis m n) :
    (coordinates (K := ℚ) (m := m) (n := n)).read i (basis j) = if i = j then 1 else 0 := by
  rcases i with i | i | (_ | _) <;> rcases j with j | j | (_ | _) <;>
    simp [coordinates, basis, Pi.single_apply]

section Rational
variable (U : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ)

private def lhs : TestRows n → State m n ℚ → ℚ
  | .inl (false, false) => fun z => z.2.2.1
  | .inl (false, true) => fun z => z.2.2.2
  | .inl (true, false) => fun z => (N : ℚ) * z.2.2.1 - z.2.2.2
  | .inl (true, true) => fun z => z.2.1 ⬝ᵥ v
  | .inr (i, false) => fun z => z.2.2.2 - (z.2.1 i - ((H a b)ᵀ *ᵥ z.1) i)
  | .inr (i, true) => fun z => z.2.2.2 + (z.2.1 i - ((H a b)ᵀ *ᵥ z.1) i)

private theorem lhs_eq (i : TestRows n) (z : State m n ℚ) :
    (loop U v a b N).G i z = lhs a b N v i z := by
  rcases i with ⟨_|_, _|_⟩ | ⟨i, _|_⟩ <;> rfl

theorem forward_bits (s : ℕ) (one : 1 < 2^s) (hN : N < 2^s)
    (hU : ∀ i j, Fits s (U i j)) (hv : ∀ i, Fits s (v i)) :
    let L := loop U v a b N
    (∀ i, Fits s (L.b i)) ∧ (∀ i, Fits s ((coordinates (K := ℚ) (m := m) (n := n)).read i L.u)) ∧
    (∀ i j, Fits s ((coordinates (K := ℚ) (m := m) (n := n)).read i (L.F (basis j)))) ∧
    (∀ i j, Fits s (L.G i (basis j))) := by
  have z : Fits s 0 := by simp [Fits, one, zero_lt_one.trans one]
  have o : Fits s 1 := by simp [Fits, one]
  have no : Fits s (-1) := by simpa [Fits] using o
  have h : Fits s N := by simp [Fits, hN, one]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (⟨_|_, _|_⟩ | ⟨i, _|_⟩) <;> first | exact z | exact o
  · intro i
    change Fits s ((coordinates (K := ℚ) (m := m) (n := n)).read i (0 : State m n ℚ))
    rwa [map_zero]
  · intro i j
    change Fits s ((coordinates (K := ℚ) (m := m) (n := n)).read i (update U (basis j)))
    rcases i with i | i | (_ | _) <;> rcases j with j | j | (_ | _) <;>
      simp [coordinates, update, basis, Pi.single_apply, z, o, hU]
    all_goals split <;> assumption
  · intro i j
    rw [lhs_eq]
    rcases i with ⟨_|_, _|_⟩ | ⟨i, _|_⟩ <;> rcases j with j | j | (_ | _) <;>
      simp [lhs, basis, H, Function.swap, Pi.single_apply, z, o, h, no, hv]
    all_goals try split_ifs
    all_goals try simp [z, o, no]

end Rational
end
end SLC.Markov
