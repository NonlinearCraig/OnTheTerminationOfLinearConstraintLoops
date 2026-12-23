import SLC.Paper.StackCodeAlphabet

/-!
# Binary payload of the stack inputs in Lemma 46

Use the unreduced fraction with denominator B^n. The numerator may be
zero and the stack may be empty. A zero numerator is given one bit.
-/

namespace SLC.StackCode

variable {m B : ℕ}

def bits (a : ℕ) := a.log2 + 1

theorem rational_code (hb : m+1 < B) (s : Stack m) :
    code B s = (word B s.length s : ℚ) / (B^s.length : ℕ) := by
  have hp : 0 < B := by omega
  have pos : (0 : ℚ) < B := by exact_mod_cast hp
  have e := residual hb s.length s
  rw [List.drop_length,code] at e
  rw [Nat.cast_pow,eq_div_iff (pow_pos pos _).ne']
  linarith only [e]

private theorem width (hb : 0 < B) (a n : ℕ) (h : a ≤ B^n) :
    bits a ≤ bits B * n + 1 := by
  have b : B < 2^bits B := (Nat.log2_lt hb.ne').mp (Nat.lt_succ_self _)
  have bound : a < 2^(bits B*n+1) := by
    have le := h.trans (Nat.pow_le_pow_left b.le n)
    rw [← pow_mul] at le
    rw [pow_succ]
    have p : 0 < 2^(bits B*n) := by positivity
    omega
  by_cases zero : a = 0
  · rw [zero,show bits 0 = 1 by decide]
    omega
  exact (Nat.log2_lt zero).mpr bound

/-- Each of the two fields of the fraction uses at most
one plus the stack length times the fixed binary width of B. -/
theorem payload (hb : m+1 < B) (s : Stack m) :
    ∃ a b : ℕ, 0 < b ∧ code B s = (a : ℚ)/b ∧
      bits a ≤ bits B * s.length + 1 ∧ bits b ≤ bits B * s.length + 1 := by
  have hp : 0 < B := by omega
  exact ⟨_,_,pow_pos hp _,rational_code hb s,width hp _ _ (word_lt hb _ _).le,
    width hp _ _ le_rfl⟩

/-- A tape stores a single extra digit for the marked symbol. The left and
right coordinates together use at most four plus a linear term in the
number of cells. -/
theorem tape_payload {α σ : Type} (e : Codec m α σ) (hb : m+1 < B) (t : Tape α σ) :
    ∃ a b c d : ℕ, 0 < b ∧ 0 < d ∧
      e.point B t = ((a : ℚ)/b,(c : ℚ)/d) ∧
      bits a + bits b + bits c + bits d ≤
        2 * bits B * (t.left.length + t.right.length + 1) + 4 := by
  obtain ⟨a,b,bp,l,la,lb⟩ := payload hb (e.encodeTape t).1
  obtain ⟨c,d,dp,r,rc,rd⟩ := payload hb (e.encodeTape t).2
  refine ⟨a,b,c,d,bp,dp,Prod.ext l r,?_⟩
  simp only [Codec.encodeTape,List.length_map,List.length_cons] at la lb rc rd
  linarith only [la,lb,rc,rd]

end SLC.StackCode
