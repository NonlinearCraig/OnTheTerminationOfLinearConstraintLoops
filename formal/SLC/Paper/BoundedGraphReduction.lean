import SLC.Paper.BoundedGraphHeight

/-!
# The reductions in Theorem 32 and Corollaries 44 and 49

For fixed alphabet and control, give explicit bit bounds linear in
the tape width for the radius, coefficients and binary runtime threshold.
The same simulation feeds both bounded constructions.
-/

namespace SLC.BoundedGraph.Tape

variable {Q b s : ℕ}

def bits (Q b s : ℕ) := (2*Q+b+4)*(2*(s+1)+2)+1

def coeffBits (Q b s : ℕ) := 8*(b+1)^2 + bits Q b s

def thresholdBits (Q b s : ℕ) := (bits Q b s+1)*Fintype.card (Col Q b)+1

theorem radius_bits (Q s : ℕ) (hb : 0 < b) : radius Q b s < 2^bits Q b s := by
  let t := 2*(s+1)+1
  let k := 2*Q+b+4
  have bound := Nat.lt_two_pow_self (n := k)
  have sb : b ≤ 2^k := by unfold k at *; omega
  have factor : 2*Q+b+3 ≤ 2^k := by unfold k at *; omega
  have less := Nat.pow_le_pow_right hb (show s ≤ t by unfold t; omega)
  have one : 1 ≤ b^t := Nat.pow_pos hb
  have times := Nat.mul_le_mul_left (Q+b+2) one
  rw [Nat.mul_one] at times
  calc
    radius Q b s ≤ (2*Q+b+3)*b^t := by
      unfold radius H
      change Q+b+b^s+(1+Q*b^t)+1 ≤ _
      linarith only [less,times]
    _ ≤ 2^k * (2^k)^t := Nat.mul_le_mul factor (Nat.pow_le_pow_left sb _)
    _ = 2^(k*(t+1)) := by rw [Nat.pow_mul]; exact Nat.pow_succ'.symm
    _ < 2^bits Q b s := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

theorem coefficient_bits (Q s : ℕ) (hb : 0 < b) :
    4*relax Q b s < (2 : ℤ)^coeffBits Q b s := by
  have h : 8*(b+1)^2 * radius Q b s < 2^coeffBits Q b s := by
    rw [coeffBits,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt Nat.lt_two_pow_self (radius_bits Q s hb)
  have e : 4*relax Q b s = ((8*(b+1)^2 * radius Q b s : ℕ) : ℤ) := by
    unfold relax
    push_cast
    ring
  rw [e]
  exact_mod_cast h

variable (M : Machine Q b) (init : Config Q b s)

/-- A fixed-row, fixed-variable simulation for every tape width. For
the isolated loop the numerical system still has bounded dimensions
independent of s. This includes machines with no feasible transition. -/
theorem reductions :
    ∃ P : Rows (Fintype.card (Col Q b)) (Fintype.card (Row Q b)),
      Isolation.Bounded ℚ P ∧ Isolation.Bounded ℝ P ∧ Isolation.Deterministic P ∧
      Isolation.Height P (4*relax Q b s) ∧ 4*relax Q b s < (2 : ℤ)^coeffBits Q b s ∧
      Boxed P (radius Q b s) ∧
      S (Fintype.card (Col Q b)) (radius Q b s) < 2^thresholdBits Q b s ∧
      (Reset.Accepts (Next M) (End M) init ↔ Nontermination P.Step) ∧
      (¬ Reset.Accepts (Next M) (End M) init ↔ FiniteTime P.Step) ∧
      (¬ Reset.Accepts (Next M) (End M) init ↔
        test P (radius Q b s) (S (Fintype.card (Col Q b)) (radius Q b s)) = true) ∧
      ∃ (n r : ℕ) (T : Rows n r), n ≤ Fintype.card (Col Q b)+4 ∧ r ≤ Fintype.card (Row Q b)+14 ∧
        Isolation.Bounded ℚ T ∧ Isolation.Deterministic T ∧
        Isolation.Height T (4*relax Q b s) ∧ ¬ Ranking.HasDepth T.Step ∧
        (¬ Reset.Accepts (Next M) (End M) init ↔
          ¬ Nontermination T.Step ∧ ¬ Ranking.HasDepth T.Step) := by
  let σ := Fintype.equivFin (Col Q b)
  let τ := Fintype.equivFin (Row Q b)
  let P := rows M init σ τ
  have bounded : Isolation.Bounded ℚ P := bounded_rows M init σ τ
  have det := deterministic_rows M init σ τ
  have box := boxed_rows M init σ τ
  have ht := height M init σ τ
  have pos : 0 < b := Nat.zero_lt_of_lt init.1.2.1.isLt
  have min : 12 ≤ 4*relax Q b s := by
    have := big_enough Q b s
    have := init.1.1.isLt
    unfold radius at *
    omega
  have accept := (simulation M init).1.trans (nt_iff M init σ τ).symm
  have reject := (not_congr accept).trans (terminates_iff box)
  obtain ⟨n,r,T,hn,hr,bt,dt,iso,trans,_⟩ := corollary44 bounded
  exact ⟨P,bounded,bounded_rows _ _ _ _,det,ht,coefficient_bits Q s pos,box,
    binary_bound _ (radius_bits Q s pos),accept,reject,rejection_iff _ _ _ _,
    n,r,T,hn,hr,bt,dt det,iso.size _ min ht,iso.unrankable,reject.trans trans⟩

end SLC.BoundedGraph.Tape
