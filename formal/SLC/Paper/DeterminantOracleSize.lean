import SLC.Paper.DeterminantOracle
import SLC.Paper.DeterminantSize
import SLC.Paper.MarkovEmbedDepthBits
import Mathlib.Data.Fintype.Pi

/-!
# Theorem 52, bounds on the guess and the oracle questions

A guess has n+1 labels. We bound its cardinality and the width of the
integer data and exponents in every question. The depth version first
uses the explicit two-coordinate clock of Theorem 50.
-/

namespace SLC.Determinant

open AffineThreshold Markov TimedRows

variable {m n k s : ℕ}

def guessBits (m n s : ℕ) := (s+m+n+2)*(n+1)

theorem guess_card (m n : ℕ) (hk : k < 2^s) :
    Fintype.card (Guess m n k) ≤ 2^(guessBits m n s) := by
  have a : (k+1)*m ≤ 2^(s+m+(n+1)) := by
    rw [pow_add,pow_add]
    exact (Nat.mul_le_mul hk (Nat.lt_two_pow_self (n := m)).le).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  have b : n+1 ≤ 2^(s+m+(n+1)) := by
    rw [pow_add]
    exact (Nat.lt_two_pow_self (n := n+1)).le.trans
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  have le : (k+1)*m + (n+1) ≤ 2^(s+m+n+2) := by
    rw [show s+m+n+2 = s+m+(n+1)+1 by omega,pow_succ]
    omega
  rw [guessBits,pow_mul]
  simpa [Guess,Label,GuardIndex] using Nat.pow_le_pow_left le (n+1)

def questionBits (m n s : ℕ) := heightBudget m n s + s + 1

structure Short (n k s : ℕ) (u : Block 0) : Prop where
  width : FitsBlock s u
  dimension : u.dim ≤ n+1
  exponent : u.e ≤ k

theorem Short.opposite {u : Block 0} (h : Short n k s u) :
    Short n k s (Determinant.opposite u) := by
  refine ⟨⟨h.width.exp,?_,h.width.right,h.width.mat⟩,h.dimension,h.exponent⟩
  intro i
  simpa only [Determinant.opposite,Pi.neg_apply,Int.natAbs_neg] using h.width.left i

private theorem short_constant (n k : ℕ) {z : ℤ} (hz : z.natAbs ≤ 1) (pos : 1 < 2^s) :
    Short n k s (constant z) := by
  have zero := Nat.zero_lt_one.trans pos
  exact ⟨⟨zero,fun _ => hz.trans_lt pos,fun _ => pos,fun _ _ => zero⟩,
    Nat.succ_pos _,Nat.zero_le _⟩

private theorem one_small (m n s : ℕ) : 1 < 2^questionBits m n s := by
  unfold questionBits
  simp

variable (P : Loop ℚ (Fin n → ℚ) (Fin m))

private theorem update_small (i j : Fin (n+1)) :
    (integerUpdate P i j).natAbs ≤ height P := by
  have h := (cleared P).smallM j i
  rw [← integerUpdate_cast] at h
  have z : |integerUpdate P i j| ≤ (height P : ℤ) := by exact_mod_cast h
  obtain ⟨_,_⟩ := abs_le.mp z
  omega

private theorem guard_small (l : Fin m) (i : Fin (n+1)) :
    (integerGuard P l i).natAbs ≤ height P := by
  have h := (cleared P).smallW l i
  rw [← integerGuard_cast] at h
  have z : |integerGuard P l i| ≤ (height P : ℤ) := by exact_mod_cast h
  obtain ⟨_,_⟩ := abs_le.mp z
  omega

theorem atom_short (hk : k < 2^s)
    (hM : ∀ i, Fits s (tableM P i)) (hW : ∀ i, Fits s (tableW P i))
    (i : Fin (n+1)) (c : Label m n k) :
    Short n k (questionBits m n s) (atom P i c) := by
  have one := one_small m n s
  have big : height P < 2^questionBits m n s :=
    (height_bits P s hM hW).trans_le (Nat.pow_le_pow_right (by decide) (by unfold questionBits; omega))
  have time : k < 2^questionBits m n s :=
    hk.trans_le (Nat.pow_le_pow_right (by decide) (by unfold questionBits; omega))
  rcases c with ⟨t,l⟩ | j
  · refine ⟨⟨Nat.lt_of_le_of_lt (Nat.le_of_lt_succ t.isLt) time,?_,
      fun d => (guard_small P l d).trans_lt big,fun d e => (update_small P d e).trans_lt big⟩,
      le_rfl,Nat.le_of_lt_succ t.isLt⟩
    intro d
    change ((Pi.single i 1 : Fin (n+1) → ℤ) d).natAbs < _
    rw [Pi.single_apply]
    split
    · exact one
    · exact Nat.zero_lt_one.trans one
  · exact short_constant n k (by split <;> decide) one

theorem question_short (hk : k < 2^s)
    (hM : ∀ i, Fits s (tableM P i)) (hW : ∀ i, Fits s (tableW P i))
    (g : Guess m n k) (q : Query (n+1)) (i j : Fin (n+1)) :
    Short n k (questionBits m n s) (questions P g q i j) := by
  have base (t : Option (Fin (n+1))) :
      Short n k (questionBits m n s) (replace (selected P g) (targetZ n) t i j) := by
    cases t with
    | none => exact atom_short P hk hM hW _ _
    | some l =>
      simp only [replace]
      split
      · apply short_constant _ _ _ (one_small _ _ _)
        cases i using Fin.lastCases <;> simp [targetZ]
      · exact atom_short P hk hM hW _ _
  unfold questions batch
  split
  · exact base _
  · unfold negateRow
    split
    · exact (base _).opposite
    · exact base _

/-- Simultaneous bounds for runtime and depth verification. -/
theorem verification_size (hk : k < 2^s)
    (hM : ∀ i, Fits s (tableM P i)) (hW : ∀ i, Fits s (tableW P i)) :
    Fintype.card (Guess m n k) ≤ 2^guessBits m n s ∧
    Fintype.card (Query (n+1)) = (n+2)*2 ∧
    (∀ (g : Guess m n k) q i j, Short n k (questionBits m n s) (questions P g q i j)) ∧
    Fintype.card (Guess (m+4) (n+2) k) ≤ 2^guessBits (m+4) (n+2) s ∧
    Fintype.card (Query (n+3)) = (n+4)*2 ∧
    ∀ (g : Guess (m+4) (n+2) k) q i j,
      Short (n+2) k (questionBits (m+4) (n+2) (s+1))
        (questions (MarkovEmbed.flatten (P.toTime k)) g q i j) :=
  ⟨guess_card _ _ hk,count_queries _,question_short P hk hM hW,
    guess_card _ _ hk,count_queries _,question_short _
      (hk.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
      (MarkovEmbed.clock_M_fits P k hM) (MarkovEmbed.clock_W_fits P hk hW)⟩

/-- Mathematical specification of an oracle answer. The verifier itself
is the executable function check, parameterized by the oracle. -/
noncomputable def signOracle : Oracle :=
  fun _ A => decide (0 < (entries A).det)

theorem signOracle_correct : Correct signOracle := by
  intro r A
  simp [signOracle,Positive]

theorem theorem52_oracle (hk : 1 ≤ k) :
    (P.Time k ↔ ∃ g : Guess m n k, check P signOracle g = true) ∧
    ((castLoop ℝ P).Time k ↔ ∃ g : Guess m n k, check P signOracle g = true) ∧
    (P.Depth k ↔ ∃ g : Guess (m+4) (n+2) k,
      check (MarkovEmbed.flatten (P.toTime k)) signOracle g = true) ∧
    ((castLoop ℝ P).Depth k ↔ ∃ g : Guess (m+4) (n+2) k,
      check (MarkovEmbed.flatten (P.toTime k)) signOracle g = true) :=
  theorem52_verification P signOracle signOracle_correct hk

end SLC.Determinant
