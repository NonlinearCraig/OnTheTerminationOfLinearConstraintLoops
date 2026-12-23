import SLC.Paper.TimedRowsAffine
import SLC.Paper.TimedRowsSize
import Mathlib.Data.Fintype.Option

/-!
# Lemma 53, equations at prescribed times

The main results are `System.lemma53` for runtime and `System.thresholds`
for the two threshold tests. This file gives a binary realization of the
compiler's output and its exact payload size. Its index sets and the
chosen input width are parameters to the decoder. A running-time bound
for implementing the compiler in a bit-cost model is a separate question.
-/

namespace SLC.TimedRows

namespace Binary

def write (w : ℕ) (z : ℤ) (h : z.natAbs < 2^w) : BitVec (w+1) :=
  BitVec.ofNatLT (z + ↑((2:ℕ)^w)).toNat (by rw [pow_succ]; omega)

def read (w : ℕ) (v : BitVec (w+1)) : ℤ := (v.toNat : ℤ) - ↑((2:ℕ)^w)

theorem read_write (w : ℕ) (z : ℤ) (h : z.natAbs < 2^w) : read w (write w z h) = z := by
  rw [read,write,BitVec.toNat_ofNatLT]
  omega

variable {C R : Type} {b : ℕ}

def encode (f : Form C) (hf : f.Small (System.bound b)) :
    Option C → BitVec (2*b+4)
  | none => write _ f.offset (hf.2.trans_lt (System.bit_bound b))
  | some j => write _ (f.coeff j) ((hf.1 j).trans_lt (System.bit_bound b))

def decode (a : Option C → BitVec (2*b+4)) : Form C :=
  ⟨fun j => read (2*b+3) (a (some j)),read (2*b+3) (a none)⟩

theorem decode_encode (f : Form C) (hf : f.Small (System.bound b)) :
    decode (b := b) (encode f hf) = f := by
  simp only [decode,encode,read_write]

/-- First the threshold, then the update/guard array. Each row starts
with its offset, followed by its linear coefficients. -/
structure Payload (C R : Type) (b : ℕ) where
  threshold : BitVec (b+1)
  matrix : (C ⊕ R) → Option C → BitVec (2*b+4)

def unpack (a : Payload C R b) : ℕ × Program C R :=
  (a.threshold.toNat,
    ⟨fun c => decode (b := b) (a.matrix (.inl c)),fun r => decode (b := b) (a.matrix (.inr r))⟩)

end Binary

namespace System

open Binary

variable {S : System} {b : ℕ}

def payload (hb : S.Fits b) : Payload S.Col S.Row b where
  threshold := BitVec.ofNatLT S.k (by
    have pos : 1 ≤ (2 : ℕ)^b := Nat.pow_pos (by decide)
    have le := hb.k_le
    rw [pow_succ]
    omega)
  matrix
    | .inl c => encode _ (small_update hb c)
    | .inr r => encode _ (small_guard hb r)

theorem payload_correct (hb : S.Fits b) :
    Binary.unpack (payload hb) = (S.k,S.compile) := by
  simp only [Binary.unpack,payload,BitVec.toNat_ofNatLT,decode_encode,compile]

/-- Exact bit count for all coefficients and offsets and the binary k.
The dimension metadata are external to this count. -/
theorem payload_bits (S : System) (b : ℕ) :
    (b+1) + Fintype.card (S.Col ⊕ S.Row) * Fintype.card (Option S.Col) * (2*b+4) =
    (b+1) + ((3+S.n+S.m+S.total) + (5+2*(S.total+S.m+S.r))) *
      (4+S.n+S.m+S.total) * (2*b+4) := by
  rw [Fintype.card_sum,Fintype.card_option,S.dimensions.1,S.dimensions.2]
  unfold cols guardsCount
  ring

/-- Correctness after decoding. No matrix power, input term or variable
assignment is supplied to the decoder. -/
theorem binary_lemma53 (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (hb : S.Fits b) :
    let output := Binary.unpack (payload hb)
    let P := output.2.asLoop K
    1 ≤ output.1 ∧ P.TimeGap output.1 ∧
    (Runtime P.Edge (output.1+1) ↔ S.Feasible K) ∧
    (Runtime P.Edge output.1 ↔ ¬ S.Feasible K) := by
  rw [payload_correct]
  exact S.lemma53

end System
end SLC.TimedRows
