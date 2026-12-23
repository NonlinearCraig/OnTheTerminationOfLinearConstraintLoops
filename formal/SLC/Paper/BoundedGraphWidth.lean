import SLC.Paper.BoundedGraphBox

/-!
# Polynomial widths in Corollaries 44 and 49

The input consists of integral rows bounded in magnitude by 2^b.
No coordinate bound on the polyhedron is needed as additional data.
-/

namespace SLC.BoundedGraph
open IntegerHull

variable {d r b : ℕ} {P : Rows d r} {K : Type}
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def inputRadius (d b : ℕ) := Box.bound d (2^b)
def coordinateBits (d b : ℕ) := Box.rayExponent d b + 1
def cutoffBits (d b : ℕ) := (coordinateBits d b+1)*d+1

theorem radius_bits (d b : ℕ) : inputRadius d b < 2^coordinateBits d b :=
  (Box.bound_pow d b).trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

theorem cutoff_bits (d b : ℕ) : S d (inputRadius d b) < 2^cutoffBits d b :=
  binary_bound _ (radius_bits _ _)

theorem height_iff {H : ℕ} : Isolation.Height P (H:ℤ) ↔ Box.Height P H := by
  have aux (u : ℤ) : |u| ≤ (H:ℤ) ↔ u.natAbs ≤ H := by rw [abs_le]; omega
  simp only [Isolation.Height,Box.Height,aux,forall_and]

theorem coordinates (finite : Isolation.Bounded K P) (height : Box.Height P (2^b)) :
    Boxed P (inputRadius d b) ∧
    ∀ x y, P.Step x y → Box.Fits (coordinateBits d b) (x,y) := by
  have h : Boxed P (inputRadius d b) := input_box finite (Nat.pow_pos (by decide)) height
  have down (u : ℤ) (hu : |u| ≤ (inputRadius d b:ℤ)) : u.natAbs < 2^coordinateBits d b := by
    have := abs_le.mp hu
    have := radius_bits d b
    omega
  exact ⟨h,fun x y e => ⟨fun i => down _ ((h x y e).1 i),fun i => down _ ((h x y e).2 i)⟩⟩

/-- The cutoff S is determined by the dimensions and input width alone. -/
theorem corollary49_bits (finite : Isolation.Bounded K P) (height : Box.Height P (2^b)) :
    let B := inputRadius d b
    Boxed P B ∧ B < 2^coordinateBits d b ∧ S d B < 2^cutoffBits d b ∧
      (∀ k, test P B k = true ↔ Cap P.Step k) ∧
      (FiniteTime P.Step ↔ Cap P.Step (S d B)) ∧
      (¬ Nontermination P.Step ↔ test P B (S d B) = true) ∧
      (¬ Nontermination P.Step → ∃ f : Vec d → ℕ,
        (∀ x, f x < S d B) ∧ (∀ x n, PathFrom P.Step x n ↔ n ≤ f x) ∧
        ∀ x y, P.Step x y → f y < f x) := by
  have box := (coordinates finite height).1
  obtain ⟨_,_,correct,time,term,_⟩ := corollary49 box
  exact ⟨box,radius_bits _ _,cutoff_bits _ _,correct,time,
    term.trans (correct _).symm,remaining_rank box⟩

theorem coordinateBits_mono {n : ℕ} (h : n ≤ d) (b : ℕ) :
    coordinateBits n b ≤ coordinateBits d b := by
  unfold coordinateBits Box.rayExponent
  exact Nat.succ_le_succ (Nat.mul_le_mul (by omega) (by omega))

theorem cutoffBits_mono {n : ℕ} (h : n ≤ d) (b : ℕ) :
    cutoffBits n b ≤ cutoffBits d b :=
  Nat.succ_le_succ (Nat.mul_le_mul (Nat.succ_le_succ (coordinateBits_mono h b)) h)

/-- The target of isolation still has polynomial coordinate and path widths.
Four extra coefficient bits cover the fixed constants of the construction. -/
theorem corollary44_bits [Archimedean K] (finite : Isolation.Bounded K P)
    (height : Box.Height P (2^b)) :
    ∃ (n m : ℕ) (Q : Rows n m), n ≤ d+4 ∧ m ≤ r+14 ∧
      Isolation.Bounded K Q ∧ Box.Height Q (2^(b+4)) ∧
      (Isolation.Deterministic P → Isolation.Deterministic Q) ∧
      Isolation.Isolates P Q ∧ Boxed Q (inputRadius n (b+4)) ∧
      inputRadius n (b+4) < 2^coordinateBits (d+4) (b+4) ∧
      S n (inputRadius n (b+4)) < 2^cutoffBits (d+4) (b+4) ∧
      (FiniteTime P.Step ↔ ¬ Nontermination Q.Step ∧ ¬ Ranking.HasDepth Q.Step) ∧
      (FiniteTime P.Step ↔ FiniteTime Q.Step) := by
  obtain ⟨n,m,Q,hn,hm,fin,det,iso,time,same⟩ := corollary44 finite
  have input : Box.Height P (2^(b+4)) := by
    have le := Nat.pow_le_pow_right (show 0 < 2 by decide) (show b ≤ b+4 by omega)
    exact fun i => ⟨(height i).1.trans le,fun j => ((height i).2.1 j).trans le,
      fun j => ((height i).2.2 j).trans le⟩
  have c : 12 ≤ (↑(2^(b+4) : ℕ):ℤ) := by
    have le := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 4 ≤ b+4 by omega)
    omega
  have out := height_iff.mp (iso.size _ c (height_iff.mpr input))
  exact ⟨n,m,Q,hn,hm,fin,out,det,iso,(coordinates fin out).1,
    (radius_bits n _).trans_le (Nat.pow_le_pow_right (by decide) (coordinateBits_mono hn _)),
    (cutoff_bits n _).trans_le (Nat.pow_le_pow_right (by decide) (cutoffBits_mono hn _)),
    time,same⟩

end SLC.BoundedGraph
