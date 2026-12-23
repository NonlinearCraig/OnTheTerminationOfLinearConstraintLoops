import SLC.Paper.SubsetClasses
import Mathlib.Data.Fintype.Option

/-!
# Signed fixed-width payload for the two matrices and right hand side

A number z with |z| < 2^w is stored as z + 2^w in w+1 bits. The
dimensions and the chosen input width are parameters to the decoder.
The equality below counts payload bits, without headers.
-/

namespace SLC.SubsetRows.FiniteInstance

open Fields

def encodeInt (w : ℕ) (z : ℤ) (h : z.natAbs < 2^w) : BitVec (w+1) :=
  BitVec.ofNatLT (z + ↑((2:ℕ)^w)).toNat (by rw [pow_succ]; omega)

def decodeInt (w : ℕ) (v : BitVec (w+1)) := (v.toNat : ℤ) - ↑((2:ℕ)^w)

theorem decode_encode (w : ℕ) (z : ℤ) (h : z.natAbs < 2^w) :
    decodeInt w (encodeInt w z h) = z := by
  rw [decodeInt,encodeInt,BitVec.toNat_ofNatLT]
  omega

/-- A row has the two blocks A and B and one final entry for its bound. -/
abbrev Entry (n : ℕ) := Option (Fin (dimension n) ⊕ Fin (dimension n))

def entry (I : FiniteInstance) (i : Fin (count I.n)) : Entry I.n → ℤ
  | .some (.inl j) => indexed (A I.data) i j
  | .some (.inr j) => indexed (B I.data) i j
  | .none => c I.n i

def Fits (I : FiniteInstance) (b : ℕ) : Prop :=
  (∀ i, I.a i < 2^b) ∧ I.target < 2^b

def width (n b : ℕ) := 6*n+b+3

theorem entry_bound (I : FiniteInstance) {b : ℕ} (hb : I.Fits b)
    (i : Fin (count I.n)) (j : Entry I.n) :
    (I.entry i j).natAbs < 2^(width I.n b) := by
  have ha (k : ℕ) (hk : k < I.data.n) : I.data.a k < 2^b := by
    simpa [data,finite,show k < I.n from hk] using hb.1 ⟨k,hk⟩
  obtain ⟨h,h'⟩ := indexed_bits I.data b ha hb.2 i
  rcases j with _|j|j
  · have hpow : 2^1 ≤ (2:ℕ)^width I.n b :=
      Nat.pow_le_pow_right (by decide) (by unfold width; omega)
    exact h.trans_lt (lt_of_lt_of_le (by decide) hpow)
  · exact (h' j).1
  · exact (h' j).2

def payload (I : FiniteInstance) {b : ℕ} (hb : I.Fits b) :
    Matrix (Fin (count I.n)) (Entry I.n) (BitVec (width I.n b + 1)) :=
  Matrix.of fun i j => encodeInt _ _ (I.entry_bound hb i j)

theorem read_entry (I : FiniteInstance) {b : ℕ} (hb : I.Fits b)
    (i : Fin (count I.n)) (j : Entry I.n) :
    decodeInt _ (I.payload hb i j) = I.entry i j := decode_encode _ _ (I.entry_bound hb i j)

theorem payload_bits (n b : ℕ) :
    Fintype.card (Fin (count n)) * Fintype.card (Entry n) * (width n b + 1) =
      (4 * (n*n) + 15) * (n*n+n+5) * (6*n+b+4) := by
  unfold Entry
  rw [Fintype.card_fin,Fintype.card_option,Fintype.card_sum,Fintype.card_fin,
    ← two_mul]
  exact dense_bits n b

/-- The matrix relation can be recovered from the bits without knowing
any of the Subset Sum coefficients. -/
def readRelation {n b : ℕ} {K : Type} [CommRing K] [LinearOrder K]
    (P : Matrix (Fin (count n)) (Entry n) (BitVec (width n b + 1)))
    (x y : Fin (dimension n) → K) : Prop :=
  ∀ i, (decodeInt _ (P i none) : K) ≤
    (∑ j, (decodeInt _ (P i (some (.inl j))) : K) * x j) +
    ∑ j, (decodeInt _ (P i (some (.inr j))) : K) * y j

theorem payload_correct (K : Type) [CommRing K] [LinearOrder K]
    (I : FiniteInstance) {b : ℕ} (hb : I.Fits b) :
    readRelation (K := K) (I.payload hb) = Relation I.data := by
  funext x y
  simp only [readRelation,read_entry,entry,Relation]
  rfl

theorem payload_iff (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (I : FiniteInstance) {b : ℕ} (hb : I.Fits b) :
    Nontermination (readRelation (K := K) (I.payload hb)) ↔ I.Yes := by
  rw [payload_correct,field_iff,yes_iff]

end SLC.SubsetRows.FiniteInstance
