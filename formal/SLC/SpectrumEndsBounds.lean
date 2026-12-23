import SLC.SpectrumEndsMatrix
import SLC.SpectrumEndsRows
import SLC.SpectrumRows

/-!
# The endpoint systems over an ordered field

The matrices below are the ones extracted from the integer row systems.
The same entry bound as for the four-variable construction suffices.
-/

namespace SLC.SpectrumEnds

open SLC.Spectrum

private theorem box_A (t : ℕ) : (boxRows t).A =
    ![![1,0],![-1,0],![0,1],![0,-1],![-1,-2],![1,2],![0,-1],![0,1]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem box_B (t : ℕ) : (boxRows t).B =
    ![0,0,0,0,![1,0],![-1,0],![0,1],![0,-1]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem down_A (t : Option ℕ) : (downRows t).A =
    ![![1],![-enabled t],![-1],![1]] := by
  funext i j
  cases t <;> fin_cases i <;> fin_cases j <;> rfl

private theorem down_B (t : Option ℕ) : (downRows t).B =
    ![0,0,![1],![-1]] := by
  funext i j
  cases t <;> fin_cases i <;> fin_cases j <;> rfl

private theorem identity_A : identityRows.A = ![![-1],![1]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem identity_B : identityRows.B = ![![1],![-1]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem fixed_bound (t : Option ℕ) : 2 ≤ cost 0 t := by
  unfold cost
  have := sq_nonneg (((t.getD 0 : ℕ) : ℤ) + 1)
  omega

theorem box_entry_bound (t : ℕ) :
    (∀ i j, |(boxRows t).A i j| ≤ cost 0 (some t)) ∧
    (∀ i j, |(boxRows t).B i j| ≤ cost 0 (some t)) ∧
    (∀ i, |(boxRows t).rhs i| ≤ cost 0 (some t)) := by
  have c : (boxRows t).rhs = ![0,1-(t : ℤ),0,-1,-1,1,0,0] := rfl
  have b := fixed_bound (some t)
  have b₀ : 0 ≤ cost 0 (some t) := by omega
  have b₁ : 1 ≤ cost 0 (some t) := by omega
  have bt : |1-(t : ℤ)| ≤ cost 0 (some t) := by
    simp only [abs_le,cost,Option.getD_some]
    constructor <;> linarith only [sq_nonneg (t : ℤ),Nat.cast_nonneg (α := ℤ) t]
  simp [Fin.forall_fin_succ,box_A,box_B,c,b₀,b₁,b,bt]

theorem down_entry_bound (t : Option ℕ) :
    (∀ i j, |(downRows t).A i j| ≤ cost 0 t) ∧
    (∀ i j, |(downRows t).B i j| ≤ cost 0 t) ∧
    (∀ i, |(downRows t).rhs i| ≤ cost 0 t) := by
  have c : (downRows t).rhs = ![1,-((t.getD 0 : ℕ) : ℤ),-1,1] := rfl
  have b := fixed_bound t
  have b₀ : 0 ≤ cost 0 t := by omega
  have b₁ : 1 ≤ cost 0 t := by omega
  have bt : ((t.getD 0 : ℕ) : ℤ) ≤ cost 0 t := by
    unfold cost
    linarith only [sq_nonneg ((t.getD 0 : ℕ) : ℤ),Nat.cast_nonneg (α := ℤ) (t.getD 0)]
  have be : |enabled t| ≤ cost 0 t := by
    cases t <;> simp only [enabled,abs_zero,abs_one] <;> omega
  simp [Fin.forall_fin_succ,down_A,down_B,c,b₀,b₁,be,bt]

theorem identity_entry_bound :
    (∀ i j, |identityRows.A i j| ≤ cost 0 none) ∧
    (∀ i j, |identityRows.B i j| ≤ cost 0 none) ∧
    (∀ i, |identityRows.rhs i| ≤ cost 0 none) := by
  have c : identityRows.rhs = ![0,0] := rfl
  simp [Fin.forall_fin_succ,identity_A,identity_B,c,cost]

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem box_matrix_iff (t : ℕ) (x y : Fin 2 → F) :
    MatrixStep (boxRows t) x y ↔
      0 ≤ x 0 ∧ x 0 ≤ (t : F)-1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧
      y 0 = x 0 + 2*x 1 - 1 ∧ y 1 = x 1 := by
  have c : (boxRows t).rhs = ![0,1-(t : ℤ),0,-1,-1,1,0,0] := rfl
  simp [MatrixStep,Fin.forall_fin_succ,Fin.sum_univ_succ,box_A,box_B,c]
  intro _
  constructor
  · rintro ⟨a,b,d,e,f,g,h⟩
    exact ⟨by linarith only [a],b,d,by linarith only [e,f],le_antisymm h g⟩
  · rintro ⟨a,b,d,e,f⟩
    exact ⟨by linarith only [a],b,d,by linarith only [e],by linarith only [e],f.ge,f.le⟩

theorem down_matrix_iff (t : Option ℕ) (x y : Fin 1 → F) :
    MatrixStep (downRows t) x y ↔
      1 ≤ x 0 ∧ (∀ n, t = some n → x 0 ≤ (n : F)) ∧ y 0 = x 0 - 1 := by
  have c : (downRows t).rhs = ![1,-((t.getD 0 : ℕ) : ℤ),-1,1] := rfl
  cases t <;> simp [MatrixStep,Fin.forall_fin_succ,down_A,down_B,c,enabled]
  all_goals intros; constructor <;> intro h <;> repeat' first | constructor | linarith

theorem identity_matrix_iff (x y : Fin 1 → F) :
    MatrixStep identityRows x y ↔ y 0 = x 0 := by
  have c : identityRows.rhs = ![0,0] := rfl
  simp [MatrixStep,Fin.forall_fin_succ,identity_A,identity_B,c]
  constructor <;> intro h <;> repeat' first | constructor | linarith

end SLC.SpectrumEnds
