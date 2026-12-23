import SLC.Paper.TilingCode
import SLC.Paper.TimedRows

/-!
# Theorem 48, reduction of square tiling to the integer runtime threshold

The mathematical reduction includes the promise, a one-component affine
ranking, both implications for actual integer matrices and a signed binary
payload. The complexity classification of the source problem and the bit
cost of running the compiler are separate from these statements.
-/

namespace SLC.Tiling

open TimedRows

def threshold (W : ℕ) := N W-1

variable {b W k : ℕ} (T : Table b)

/-- All permitted lengths of the numbered integer loop. -/
theorem lengths (hw : 2 ≤ W) (m : ℕ) :
    Path (Coding.system (code T W)).Step m ↔
      m ≤ threshold W ∨ m = threshold W + 1 ∧ Tiled T W := by
  have hn := side_lt hw
  rw [code_path,path_iff hw,threshold,show N W - 1 + 1 = N W by omega]
  exact or_congr (by omega) Iff.rfl

/-- The affirmative threshold question represents the complement of
tiling. The promise follows without a nonemptiness assumption. -/
theorem theorem48 (hw : 2 ≤ W) :
    1 ≤ threshold W ∧
    (code T W).1 = 14+2*b ∧ (code T W).2.1 = 75+6*b+2*b^2 ∧
    Ranking.Multiphase (Coding.system (code T W)).Step
      (fun _ : Fin 1 => (ranker b W).eval) ∧
    (Runtime (Coding.system (code T W)).Step (threshold W+1) ↔ Tiled T W) ∧
    (Runtime (Coding.system (code T W)).Step (threshold W) ↔ ¬ Tiled T W) ∧
    (¬Path (Coding.system (code T W)).Step (threshold W+1) ↔ ¬Tiled T W) := by
  have hn := side_lt hw
  refine ⟨by unfold threshold; omega,(shape T W).1,(shape T W).2,one_component T W,?_⟩
  rw [threshold,show N W - 1 + 1 = N W by omega,code_runtime,code_runtime,code_path,full_iff hw]
  exact ⟨(exact_length hw).1,(exact_length hw).2,Iff.rfl⟩

/-- A payload has a threshold and one row per compiled inequality.
The index none gives its right side, the other indices address the two
coefficient blocks. The decoder only needs b and the input width k. -/
abbrev Entry (b : ℕ) := Option (Bool × Fin (dim b))

structure Payload (b k : ℕ) where
  cutoff : BitVec (2*k+1)
  array : Fin (rowCount b) → Entry b → BitVec (2*k+6)

def entry (W : ℕ) (i : Fin (rowCount b)) : Entry b → ℤ
  | none => rhs T W i
  | some (s,j) => M T W s i j

theorem entry_bits (hs : W < 2^k) (hb : b < 2^k) (i : Fin (rowCount b)) (j : Entry b) :
    (entry T W i j).natAbs < 2^(2*k+5) := by
  obtain ⟨r,a⟩ := matrix_bound T W i
  cases j with
  | none => exact r.trans_lt (cap_bits hs hb)
  | some p => exact (a p.1 p.2).trans_lt (cap_bits hs hb)

theorem threshold_bits (hs : W < 2^k) : threshold W < 2^(2*k+1) := by
  have sqle := Nat.pow_le_pow_left hs.le 2
  have pos : 0 < ((2 : ℕ)^k)^2 := Nat.pow_pos (Nat.pow_pos (by decide))
  rw [pow_succ,mul_comm 2 k,pow_mul,threshold,N]
  omega

def payload (hs : W < 2^k) (hb : b < 2^k) : Payload b k where
  cutoff := BitVec.ofNatLT (threshold W) (threshold_bits hs)
  array i j := Binary.write _ _ (entry_bits T hs hb i j)

def decode (a : Payload b k) : ℕ × Coding.Input :=
  (a.cutoff.toNat,Coding.encode
    (fun i j => Binary.read (2*k+5) (a.array i (some (false,j))))
    (fun i j => Binary.read (2*k+5) (a.array i (some (true,j))))
    (fun i => Binary.read (2*k+5) (a.array i none)))

theorem payload_correct (hs : W < 2^k) (hb : b < 2^k) :
    decode (payload T hs hb) = (threshold W,code T W) := by
  simp only [decode,payload,BitVec.toNat_ofNatLT,Binary.read_write,entry,code]

/-- Exact count of matrix and threshold bits, excluding dimension metadata. -/
theorem payload_bits (b k : ℕ) :
    (2*k+1) + Fintype.card (Fin (rowCount b)) * Fintype.card (Entry b) * (2*k+6) =
      (2*k+1) + (75+6*b+2*b^2) * (2*(14+2*b)+1) * (2*k+6) := by
  simp [Entry,dim,rowCount]

theorem binary_threshold (hw : 2 ≤ W) (hs : W < 2^k) (hb : b < 2^k) :
    let p := decode (payload T hs hb)
    (Runtime (Coding.system p.2).Step (p.1+1) ↔ Tiled T W) ∧
    (Runtime (Coding.system p.2).Step p.1 ↔ ¬ Tiled T W) ∧
    (¬Path (Coding.system p.2).Step (p.1+1) ↔ ¬ Tiled T W) := by
  rw [payload_correct]
  exact (theorem48 T hw).2.2.2.2

end SLC.Tiling
