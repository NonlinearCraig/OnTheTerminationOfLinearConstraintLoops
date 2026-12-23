import SLC.Paper.ChainCone
import SLC.Paper.SubsetCodes

/-!
# Theorem 29, the five reductions on concrete finite matrices

For each Subset Sum instance the original finite relation controls the
two runtime questions. A displacement transformation gives the three
ranking questions. The transformed matrix has one additional row. The
proof includes a dense storage bound, but makes no assertion about a
complexity class or the running time of the construction.
-/

namespace SLC.SubsetRows.Depth

open Fields
open SLC.Chain (row)
open SLC.Chain.Cone (Slice Increases RationalDepth RealDepth IntegerDepth)

variable {n : ℕ}

def coeff (u : Form n) : Fin (dimension n) → ℚ := fun j => (number u j : ℤ)

theorem eval_coeff (u : Form n) (x : Fin (dimension n) → ℚ) :
    row (coeff u) x = eval u (names x) := by
  rw [Chain.row_apply,← Equiv.sum_comp (colIndex n)]
  simp only [coeff,number,Equiv.symm_apply_apply,eval,names]

variable (I : Instance)

def U (i : Row I.n) := coeff (A I i)
def V (i : Row I.n) := coeff (B I i)
def H := coeff (A I (.inl ()))

theorem height (x : Fin (dimension I.n) → ℚ) :
    row (H I) x = (unpack (names x)).h := by
  rw [H,eval_coeff]
  change eval (unit (.inl false)) (names x) = _
  rw [eval_unit]
  rfl

theorem slice (x y : Fin (dimension I.n) → ℚ) :
    Slice (U I) (V I) (H I) x y ↔ Relation I x y := by
  rw [relation_iff]
  simp only [Slice,Chain.Cone.Homogeneous,Transfer.ratRows,U,V,H,eval_coeff,Step,
    Sum.forall,rhs,Int.cast_one,Int.cast_zero]
  have right0 (t : Unit) : eval (B I (.inl t)) (names y) = 0 := eval_zero _
  have leftH (t : Unit) : A I (.inl t) = A I (.inl ()) := rfl
  simp only [right0,leftH,add_zero]
  exact ⟨fun h => ⟨fun _ => h.1,h.2.2⟩,fun h => ⟨h.1 (),fun _ => zero_le_one.trans (h.1 ()),h.2⟩⟩

theorem increasing : Increases (U I) (V I) (H I) := by
  intro x y e
  have edge := (step_iff _ _ _).mp ((relation_iff _ _ _).mp ((slice I x y).mp e))
  rw [height,height,edge.height]
  apply le_add_of_nonneg_right
  rw [edge.src.score_eq]
  exact Finset.sum_nonneg fun i hi =>
    mul_nonneg (Nat.cast_nonneg _) (edge.src.u_range i (Finset.mem_range.mp hi)).1

def Time (K : Type) [Field K] [LinearOrder K] (P : Instance) : Prop :=
  ∃ d, ∀ x l, PathFrom (Relation (K := K) P) x l → l ≤ d

theorem time_iff (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    Time K I ↔ ¬ Solvable I := by
  constructor
  · rintro ⟨d,bound⟩ yes
    obtain ⟨x,p⟩ := (field_iff K I).mpr yes
    exact Nat.not_succ_le_self d (bound x (d+1) (run_deep _ p _))
  · intro no
    refine ⟨lengthBound I,?_⟩
    rintro _ l ⟨x,_,steps⟩
    exact no_bound no (fun t => unpack (names (x t))) l fun t ht =>
      (step_iff _ _ _).mp ((relation_iff _ _ _).mp (steps t ht))

/-- The three ranking tests refer to the same transformed matrices.
The two runtime tests refer to the original Subset Sum matrices. -/
theorem theorem29_reduction :
    ((∃ k, RationalDepth (U I) (V I) (H I) k) ↔ ¬ Solvable I) ∧
    ((∃ k, RealDepth (U I) (V I) (H I) k) ↔ ¬ Solvable I) ∧
    ((∃ k, IntegerDepth (U I) (V I) (H I) k) ↔ ¬ Solvable I) ∧
    (Time ℚ I ↔ ¬ Solvable I) ∧ (Time ℝ I ↔ ¬ Solvable I) := by
  have eq : Slice (U I) (V I) (H I) = Relation (K := ℚ) I :=
    funext fun x => funext fun y => propext (slice I x y)
  have h := Chain.Cone.finite_iff _ _ _ (increasing I)
  rw [eq] at h
  have q := time_iff I ℚ
  exact ⟨h.1.trans q,h.2.1.trans q,h.2.2.trans q,q,time_iff I ℝ⟩

def outputA : Option (Row I.n) → Vec (dimension I.n)
  | none => number (A I (.inl ()))
  | some i => number (A I i) - number (B I i)

def outputB : Option (Row I.n) → Vec (dimension I.n)
  | none => 0
  | some i => number (B I i)

def outputC : Option (Row n) → ℤ
  | none => 1
  | some _ => 0

theorem coefficients (i : Option (Row I.n)) :
    (outputC i : ℚ) = Chain.Cone.rhs i ∧ ∀ j,
    (outputA I i j : ℚ) = Chain.Cone.left (U I) (V I) (H I) i j ∧
    (outputB I i j : ℚ) = Chain.Cone.right (V I) i j := by
  cases i <;> simp [outputC,outputA,outputB,Chain.Cone.rhs,Chain.Cone.left,
    Chain.Cone.right,U,V,H,coeff]

theorem output_bits (b : ℕ) (ha : ∀ i < I.n, I.a i < 2^b) (ht : I.target < 2^b)
    (i : Option (Row I.n)) :
    (outputC i).natAbs ≤ 1 ∧ ∀ j,
      (outputA I i j).natAbs < 2^(6*I.n+b+4) ∧
      (outputB I i j).natAbs < 2^(6*I.n+b+4) := by
  refine ⟨by cases i <;> simp [outputC],fun j => ?_⟩
  rw [pow_succ]
  cases i with
  | none =>
    have a := ((coefficient_bits I b ha ht (.inl ())).2 ((colIndex I.n).symm j)).1
    change (A I (.inl ()) _).natAbs < _ ∧ (0 : ℤ).natAbs < _
    omega
  | some i =>
    obtain ⟨a,c⟩ := (coefficient_bits I b ha ht i).2 ((colIndex I.n).symm j)
    simp only [outputA,outputB,Pi.sub_apply,number]
    exact ⟨(Int.natAbs_sub_le _ _).trans_lt (by omega),by omega⟩

/-- Polynomial storage of the transformed dense rows, at signed width. -/
theorem output_size (n b : ℕ) :
    Fintype.card (Option (Row n)) * (2 * dimension n + 1) * (6*n+b+5) =
    (4 * (n*n)+16) * (n*n+n+5) * (6*n+b+5) := by
  rw [Fintype.card_option,dimension,(dimensions n).1,(dimensions n).2]

end SLC.SubsetRows.Depth
