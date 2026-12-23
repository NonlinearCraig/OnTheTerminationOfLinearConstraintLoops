import SLC.Paper.DeterminantSupport
import SLC.Paper.DeterminantRows

/-!
# A nonadaptive list of determinant-sign queries

Two signs of each determinant suffice, including for zero. Replacing
one column by the target gives the Cramer numerator. The list of
matrices is formed before the Boolean answers are inspected.
-/

namespace SLC.Determinant

open Matrix TimedRows

variable {n r : ℕ}

def constant (z : ℤ) : Block 0 := ⟨1,0,fun _ => z,fun _ => 1,0,none⟩

def opposite (u : Block 0) : Block 0 := { u with a := -u.a }

theorem constant_power (z : ℤ) : (constant z).power = z := by
  simp [constant,Block.power,dotProduct]

theorem opposite_power (u : Block 0) : (opposite u).power = -u.power := by
  simp [opposite,Block.power,neg_dotProduct]

def rational (A : Input r) : Matrix (Fin r) (Fin r) ℚ :=
  (Int.castRingHom ℚ).mapMatrix (entries A)

/-- This is the only arithmetic oracle predicate. -/
def Positive (A : Input r) : Prop := 0 < (entries A).det

theorem positive_iff (A : Input r) : Positive A ↔ 0 < (rational A).det := by
  rw [Positive,rational,← RingHom.map_det]
  exact Int.cast_pos.symm

def negateRow (A : Input (n+1)) : Input (n+1) :=
  fun i j => if i = 0 then opposite (A i j) else A i j

theorem negative_iff (A : Input (n+1)) : Positive (negateRow A) ↔ (rational A).det < 0 := by
  have e : rational (negateRow A) =
      (rational A).updateRow 0 ((-1 : ℚ) • (rational A) 0) := by
    ext i j
    rw [updateRow_apply]
    by_cases h : i = 0
    · simp [rational,entries,negateRow,h,opposite_power]
    · simp [rational,entries,negateRow,h]
  rw [positive_iff,e,det_updateRow_smul,updateRow_eq_self,neg_one_mul,neg_pos]

def replace (A : Input r) (b : Fin r → ℤ) : Option (Fin r) → Input r
  | none => A
  | some l => fun i j => if j = l then constant (b i) else A i j

theorem rational_replace (A : Input r) (b : Fin r → ℤ) (l : Fin r) :
    rational (replace A b (some l)) = (rational A).updateCol l (fun i => (b i : ℚ)) := by
  ext i j
  rw [updateCol_apply]
  by_cases h : j = l <;> simp [rational,entries,replace,h,constant_power]

abbrev Query (r : ℕ) := Option (Fin r) × Bool

theorem count_queries (r : ℕ) : Fintype.card (Query r) = (r+1)*2 := by
  simp [Query]

def batch (A : Input (n+1)) (b : Fin (n+1) → ℤ) (q : Query (n+1)) : Input (n+1) :=
  if q.2 then replace A b q.1 else negateRow (replace A b q.1)

/-- A fixed Boolean test on the answer table. The flag p i permits a
nonzero coefficient of the ith column. -/
def verify (p : Fin r → Bool) (answers : Query r → Bool) : Bool :=
  decide ((answers (none,true) = true ∨ answers (none,false) = true) ∧
    ∀ i : Fin r,
      (answers (none,true) = true → ¬ answers (some i,false) = true) ∧
      (answers (none,false) = true → ¬ answers (some i,true) = true) ∧
      (¬ p i = true → ¬ answers (some i,true) = true ∧ ¬ answers (some i,false) = true))

def SignTest (p : Prop) (d c : ℚ) : Prop :=
  (0 < d → ¬ c < 0) ∧ (d < 0 → ¬ 0 < c) ∧ (¬ p → ¬ 0 < c ∧ ¬ c < 0)

theorem sign_product {p : Prop} {d x : ℚ} (hd : d ≠ 0) :
    SignTest p d (d*x) ↔ Allowed p x := by
  constructor
  · rintro ⟨pos,neg,z⟩
    constructor
    · by_contra! hx
      rcases lt_or_gt_of_ne hd with h|h
      · exact neg h (mul_pos_of_neg_of_neg h hx)
      · exact pos h (mul_neg_of_pos_of_neg h hx)
    · intro no
      have h := z no
      exact (mul_eq_zero.mp (le_antisymm (le_of_not_gt h.1) (le_of_not_gt h.2))).resolve_left hd
  · rintro ⟨hx,z⟩
    refine ⟨fun h => (mul_nonneg h.le hx).not_gt,
      fun h => (mul_nonpos_of_nonpos_of_nonneg h.le hx).not_gt,fun no => ?_⟩
    simp [z no]

theorem cramer_test (M : Matrix (Fin r) (Fin r) ℚ) (b : Fin r → ℚ) (p : Fin r → Prop) :
    ((0 < M.det ∨ M.det < 0) ∧ ∀ i, SignTest (p i) M.det (M.updateCol i b).det) ↔
      M.det ≠ 0 ∧ ∃ y : Fin r → ℚ, (∀ i, Allowed (p i) (y i)) ∧ M *ᵥ y = b := by
  have eq {y : Fin r → ℚ} (hy : M *ᵥ y = b) (i : Fin r) :
      (M.updateCol i b).det = M.det * y i := by
    rw [← cramer_apply,← hy,cramer_eq_adjugate_mulVec,mulVec_mulVec,adjugate_mul,
      smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul]
  constructor
  · rintro ⟨d,test⟩
    have hd : M.det ≠ 0 := d.elim (fun e => e.ne') (fun e => e.ne)
    have h : M *ᵥ (M.det⁻¹ • M.cramer b) = b := by
      rw [mulVec_smul,mulVec_cramer,inv_smul_smul₀ hd]
    refine ⟨hd,_,fun i => (sign_product hd).mp ?_,h⟩
    rw [← eq h]
    exact test i
  · rintro ⟨hd,y,h,hy⟩
    refine ⟨lt_or_gt_of_ne hd.symm,fun i => ?_⟩
    rw [eq hy]
    exact (sign_product hd).mpr (h i)

theorem verify_iff (A : Input (n+1)) (b : Fin (n+1) → ℤ) (p : Fin (n+1) → Bool)
    (answers : Query (n+1) → Bool) (correct : ∀ q, answers q = true ↔ Positive (batch A b q)) :
    verify p answers = true ↔ (rational A).det ≠ 0 ∧
      ∃ y : Fin (n+1) → ℚ, (∀ i, Allowed (p i = true) (y i)) ∧
        rational A *ᵥ y = fun i => (b i : ℚ) := by
  rw [← cramer_test]
  simp only [verify,decide_eq_true_eq,correct,batch,Bool.false_eq_true,if_false,if_true,
    negative_iff]
  simp only [positive_iff,rational_replace,SignTest]
  rfl

end SLC.Determinant
