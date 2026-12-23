import SLC.Paper.DeterminantQueries
import SLC.Paper.MarkovEmbedDepth
import SLC.Paper.MarkovTestRealDepth

/-!
# Nonadaptive verification in Theorem 52

Guess n+1 labels. Each label is a binary time and guard row, or a
coordinate specifying a unit column. Unit columns have forced zero weight.
A square test uses 2(n+2) sign questions, each of order n+1. Both the
matrix and the vectors inside each entry are explicit integers.
-/

namespace SLC.Determinant

open Matrix AffineThreshold TimedRows Markov

variable {m n k : ℕ}

/-- The size of this index type can be exponential. A verifier is given
only n+1 labels, and never enumerates this type when producing its queries. -/
abbrev Label (m n k : ℕ) := GuardIndex k m ⊕ Fin (n+1)
abbrev Guess (m n k : ℕ) := Fin (n+1) → Label m n k

def realColumn : Label m n k → Bool
  | .inl _ => true
  | .inr _ => false

def targetZ (n : ℕ) : Fin (n+1) → ℤ := Fin.snoc 0 (-1)

theorem target_cast (n : ℕ) : (fun i => (targetZ n i : ℚ)) = target n := by
  funext i
  cases i using Fin.lastCases <;> simp [targetZ,target]

variable (P : Loop ℚ (Fin n → ℚ) (Fin m))

def integerUpdate : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
  Matrix.of fun i j => ((factorM P • M P) j i).num

def integerGuard (l : Fin m) : Fin (n+1) → ℤ :=
  fun i => (factorW P * W P l i).num

theorem integerUpdate_cast (i j : Fin (n+1)) :
    (integerUpdate P i j : ℚ) = (factorM P • M P) j i := by
  obtain ⟨z,h⟩ := (cleared P).intM j i
  simp only [integerUpdate,Matrix.of_apply,← h,Rat.num_intCast]

theorem integerGuard_cast (l : Fin m) (i : Fin (n+1)) :
    (integerGuard P l i : ℚ) = factorW P * W P l i := by
  obtain ⟨z,h⟩ := (cleared P).intW l i
  simp only [integerGuard,← h,Rat.num_intCast]

theorem power_cast (l : Fin m) (j : ℕ) (i : Fin (n+1)) :
    (((integerUpdate P ^ j) *ᵥ integerGuard P l) i : ℚ) =
      trows P (factorM P) (factorW P) j l i := by
  induction j generalizing i with
  | zero => simp [trows,integerGuard_cast]
  | succ j ih =>
    rw [pow_succ',← Matrix.mulVec_mulVec,trows_succ]
    change ((∑ d, integerUpdate P i d * ((integerUpdate P ^ j) *ᵥ integerGuard P l) d : ℤ) : ℚ)
      = ∑ d, (factorM P • M P) d i * trows P (factorM P) (factorW P) j l d
    simp only [Int.cast_sum,Int.cast_mul,integerUpdate_cast,ih]

def vectors : Label m n k → Fin (n+1) → ℚ
  | .inl (t,l) => trows P (factorM P) (factorW P) t.val l
  | .inr j => Pi.single j 1

def atom (i : Fin (n+1)) : Label m n k → Block 0
  | .inl (t,l) => ⟨n+1,integerUpdate P,Pi.single i 1,integerGuard P l,t.val,none⟩
  | .inr j => constant (if i = j then 1 else 0)

theorem atom_power (i : Fin (n+1)) (l : Label m n k) :
    ((atom P i l).power : ℚ) = vectors P l i := by
  rcases l with ⟨t,l⟩ | j
  · simp [atom,Block.power,dotProduct,Pi.single_apply,ite_mul,vectors,power_cast]
  · by_cases h : i = j <;> simp [atom,constant_power,vectors,Pi.single_apply,h]

def selected (g : Guess m n k) : Input (n+1) := fun i j => atom P i (g j)

theorem selected_cast (g : Guess m n k) :
    rational (selected P g) = square (vectors P) g := by
  ext i j
  exact atom_power P i (g j)

theorem padded_iff (k : ℕ) :
    P.Time k ↔ Represents (vectors P (k := k)) (fun i => realColumn i = true) (target n) := by
  rw [time_weights P (factorM P) (factorW P) (cleared P).ha (cleared P).hd]
  constructor
  · rintro ⟨w,nn,e⟩
    refine ⟨Sum.elim w (fun _ => 0),?_,?_⟩
    · rintro (i|j)
      · exact ⟨nn i,fun h => False.elim (h rfl)⟩
      · exact ⟨le_rfl,fun _ => rfl⟩
    · rw [Fintype.sum_sum_type]
      simpa [vectors] using e
  · rintro ⟨w,ok,e⟩
    refine ⟨fun i => w (.inl i),fun i => (ok _).1,?_⟩
    have z (j : Fin (n+1)) : w (.inr j) = 0 := (ok _).2 (by simp [realColumn])
    rw [Fintype.sum_sum_type] at e
    simpa [z,vectors] using e

/-- Build all queries from the input and guess, before reading any answers. -/
def questions (g : Guess m n k) : Query (n+1) → Input (n+1) :=
  batch (selected P g) (targetZ n)

abbrev Oracle := (r : ℕ) → Input r → Bool

def Correct (oracle : Oracle) : Prop :=
  ∀ r (A : Input r), oracle r A = true ↔ Positive A

/-- The guess and the answer vector have fixed types determined by m,n,k.
Neither the determinant nor matrix exponentiation occurs in this code. -/
def check (oracle : Oracle) (g : Guess m n k) : Bool :=
  verify (fun i => realColumn (g i)) (fun q => oracle (n+1) (questions P g q))

variable (oracle : Oracle) (ok : Correct oracle)

include ok

theorem time_verification (k : ℕ) :
    P.Time k ↔ ∃ g : Guess m n k, check P oracle g = true := by
  rw [padded_iff,square_iff _ _ _ (fun i => ⟨Sum.inr i,rfl⟩)]
  apply exists_congr
  intro g
  unfold check questions
  rw [verify_iff _ _ _ _ (fun q => ok _ _),selected_cast,target_cast]

theorem depth_verification (hk : 1 ≤ k) :
    P.Depth k ↔ ∃ g : Guess (m+4) (n+2) k,
      check (MarkovEmbed.flatten (P.toTime k)) oracle g = true := by
  rw [← P.toTime_iff (columns ℚ (Fin n)) hk,← MarkovEmbed.flatten_time]
  exact time_verification _ oracle ok k

/-- The same verifier checks rational and real runtime and depth.
The oracle supplies only strict positivity of an integer power-entry determinant. -/
theorem theorem52_verification (hk : 1 ≤ k) :
    (P.Time k ↔ ∃ g : Guess m n k, check P oracle g = true) ∧
    ((castLoop ℝ P).Time k ↔ ∃ g : Guess m n k, check P oracle g = true) ∧
    (P.Depth k ↔ ∃ g : Guess (m+4) (n+2) k,
      check (MarkovEmbed.flatten (P.toTime k)) oracle g = true) ∧
    ((castLoop ℝ P).Depth k ↔ ∃ g : Guess (m+4) (n+2) k,
      check (MarkovEmbed.flatten (P.toTime k)) oracle g = true) :=
  ⟨time_verification P oracle ok k,
    (time_castLoop ℝ P k).trans (time_verification P oracle ok k),
    depth_verification P oracle ok hk,
    (depth_realLoop P hk).trans (depth_verification P oracle ok hk)⟩

end SLC.Determinant
