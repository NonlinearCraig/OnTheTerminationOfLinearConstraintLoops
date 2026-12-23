import SLC.Paper.SubsetRows
import SLC.RowMatrices
import Mathlib.Logic.Equiv.Finset

/-!
# Numbering the Subset Sum matrices

The natural-number tuple used by SLC.Coding is for computability.
The separate size bound in SubsetRows concerns the dense matrices.
-/

namespace SLC.SubsetRows

open Fields

abbrev dimension (n : ℕ) := Fintype.card (Col n)
abbrev count (n : ℕ) := Fintype.card (Row n)

def colIndex (n : ℕ) : Col n ≃ Fin (dimension n) := Encodable.fintypeEquivFin
def rowIndex (n : ℕ) : Row n ≃ Fin (count n) := Encodable.fintypeEquivFin

variable {K : Type} {n : ℕ}

def number (x : Col n → K) : Fin (dimension n) → K := fun i => x ((colIndex n).symm i)
def names (x : Fin (dimension n) → K) : Col n → K := fun j => x (colIndex n j)

@[simp] theorem number_names (x : Fin (dimension n) → K) : number (names x) = x := by
  funext i
  simp [number,names]

@[simp] theorem names_number (x : Col n → K) : names (number x) = x := by
  funext i
  simp [number,names]

def indexed (M : Matrix (Row n) (Col n) ℤ) :
    Matrix (Fin (count n)) (Fin (dimension n)) ℤ :=
  Matrix.of fun i => number (M ((rowIndex n).symm i))

def c (n : ℕ) : Vec (count n) := fun i => rhs ((rowIndex n).symm i)

/-- The standard numbered transition relation, interpreted in any ordered ring. -/
def Relation [CommRing K] [LinearOrder K] (I : Instance)
    (x y : Fin (dimension I.n) → K) : Prop :=
  ∀ i, (c I.n i : K) ≤
    (∑ j, ((indexed (A I) i j : ℤ) : K) * x j) +
    ∑ j, ((indexed (B I) i j : ℤ) : K) * y j

section Numbering
variable [CommRing K] [LinearOrder K]

omit [LinearOrder K] in
private lemma matrix_sum (M : Matrix (Row n) (Col n) ℤ) (i : Row n)
    (x : Fin (dimension n) → K) :
    (∑ j, ((indexed M (rowIndex n i) j : ℤ) : K) * x j) = eval (M i) (names x) := by
  rw [← Equiv.sum_comp (colIndex n)]
  simp only [indexed, Matrix.of_apply, number, Equiv.symm_apply_apply, eval, names]

theorem relation_iff (I : Instance) (x y : Fin (dimension I.n) → K) :
    Relation I x y ↔ Step I (names x) (names y) := by
  unfold Relation
  rw [← (rowIndex I.n).forall_congr_right]
  simp only [matrix_sum, c, Equiv.symm_apply_apply, Step]

theorem numbered_iff (I : Instance) :
    Nontermination (Relation (K := K) I) ↔ Nontermination (Step (K := K) I) := by
  constructor
  · rintro ⟨_,x,_,hx⟩
    exact ⟨_,fun t => names (x t),rfl,fun t => (relation_iff _ _ _).mp (hx t)⟩
  · rintro ⟨_,x,_,hx⟩
    refine ⟨_,fun t => number (x t),rfl,fun t => ?_⟩
    rw [relation_iff,names_number,names_number]
    exact hx t
end Numbering

theorem field_iff (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (I : Instance) : Nontermination (Relation (K := K) I) ↔ Solvable I :=
  (numbered_iff I).trans (infinite_iff K I)

def code (I : Instance) : Coding.Input :=
  Coding.encode (indexed (A I)) (indexed (B I)) (c I.n)

theorem code_step (I : Instance) : (Coding.system (code I)).Step = Relation (K := ℤ) I := by
  funext x y
  apply propext
  unfold code
  rw [Coding.encode_iff]
  simp only [Relation,Int.cast_id]

theorem code_iff (I : Instance) : Coding.NT (code I) ↔ Solvable I := by
  unfold Coding.NT
  rw [code_step,numbered_iff,integer_iff]

/-- Numerical entry bounds survive the enumeration of both index sets. -/
theorem indexed_bits (I : Instance) (b : ℕ)
    (ha : ∀ i < I.n, I.a i < 2^b) (ht : I.target < 2^b) (i : Fin (count I.n)) :
    (c I.n i).natAbs ≤ 1 ∧ ∀ j,
      (indexed (A I) i j).natAbs < 2^(6*I.n+b+3) ∧
      (indexed (B I) i j).natAbs < 2^(6*I.n+b+3) := by
  have h := coefficient_bits I b ha ht ((rowIndex I.n).symm i)
  exact ⟨h.1,fun j => h.2 ((colIndex I.n).symm j)⟩

/-- Actual finite data suffice for input. The padding is invisible to all statements. -/
def finite (a : Fin n → ℕ) (target : ℕ) : Instance :=
  ⟨n,fun i => if hi : i < n then a ⟨i,hi⟩ else 0,target⟩

theorem finite_iff (a : Fin n → ℕ) (target : ℕ) :
    Solvable (finite a target) ↔
      ∃ b : Fin n → ℕ, (∀ i, b i = 0 ∨ b i = 1) ∧ ∑ i, a i * b i = target := by
  constructor
  · rintro ⟨b,hb,h⟩
    refine ⟨fun i => b i,fun i => hb i i.isLt,?_⟩
    rw [← Fin.sum_univ_eq_sum_range] at h
    simpa [finite] using h
  · rintro ⟨b,hb,h⟩
    refine ⟨fun i => if hi : i < n then b ⟨i,hi⟩ else 0,?_,?_⟩
    · intro i hi
      simpa [finite,show i < n from hi] using hb ⟨i,hi⟩
    · rw [← Fin.sum_univ_eq_sum_range]
      simpa [finite] using h

/-- The same concrete matrices classify all three domains and the
integer-input code. A common denominator is quantified outside time. -/
theorem reduction (a : Fin n → ℕ) (target : ℕ) :
    let I := finite a target
    let yes := ∃ b : Fin n → ℕ, (∀ i, b i = 0 ∨ b i = 1) ∧ ∑ i, a i * b i = target
    (Coding.NT (code I) ↔ yes) ∧
    (Nontermination (Relation (K := ℚ) I) ↔ yes) ∧
    (Nontermination (Relation (K := ℝ) I) ↔ yes) ∧
    ((∃ d : ℕ, 0 < d ∧ ∃ x : ℕ → Vec (dimension n),
        ∀ t, Relation I (fun j => (x t j : ℚ) / d)
          (fun j => (x (t+1) j : ℚ) / d)) ↔ yes) := by
  let I := finite a target
  have fin := finite_iff a target
  refine ⟨(code_iff I).trans fin,(field_iff ℚ I).trans fin,
    (field_iff ℝ I).trans fin,?_⟩
  refine Iff.trans ?_ ((common_grid_iff I).trans fin)
  constructor
  · rintro ⟨d,hd,x,hx⟩
    refine ⟨d,hd,fun t => names (n := n) (x t),fun t => ?_⟩
    exact (relation_iff _ _ _).mp (hx t)
  · rintro ⟨d,hd,x,hx⟩
    refine ⟨d,hd,fun t => number (x t),fun t => ?_⟩
    change Relation I (number (grid d (x t))) (number (grid d (x (t+1))))
    rw [relation_iff,names_number,names_number]
    exact hx t

end SLC.SubsetRows
