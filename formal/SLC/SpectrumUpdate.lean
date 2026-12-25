import SLC.SpectrumInteger
import SLC.SpectrumBits
import SLC.SpectrumHull
import SLC.SpectrumEndsBounds

/-! # Affine updates and integral transition polyhedra for the integer spectrum -/
namespace SLC.Spectrum

open SpectrumEnds

variable {n r : ℕ}

/-- The same integer matrix and offset determine every permitted target. -/
def HasUpdate (P : Rows n r) : Prop :=
  ∃ (U : Fin n → Vec n) (b : Vec n), ∀ x y, P.Step x y →
    ∀ i, y i = b i + ∑ j, U i j * x j

theorem rows_update (M : ℕ) (t : Option ℕ) : HasUpdate (rows M t) := by
  let U : Fin 4 → Vec 4 := fun i j =>
    if i = j then (if i.val < 2 then 2 else 1)
    else if i = 0 ∧ j = 1 then -1
    else if i = 3 ∧ j = 2 then rate t else 0
  let b : Vec 4 := fun i => if i = 3 then -enabled t else 0
  refine ⟨U,b,fun x y h => ?_⟩
  rw [rows_eq] at h
  rw [h.2]
  intro i
  fin_cases i <;> simp [Fin.sum_univ_succ,update,sub_eq_add_neg,U,b]
  cases t <;> simp [tick,rate,enabled]
  ring

theorem box_update (t : ℕ) : HasUpdate (boxRows t) := by
  refine ⟨![![1,2],![0,1]],![-1,0],fun x y e i => ?_⟩
  rw [boxRows_eq] at e
  obtain ⟨_,_,_,_,h₀,h₁⟩ := e
  fin_cases i <;> simp [Fin.sum_univ_succ,h₀,h₁]
  ring

theorem down_update (t : Option ℕ) : HasUpdate (downRows t) := by
  refine ⟨fun _ _ => 1,fun _ => -1,fun x y e i => ?_⟩
  rw [downRows_eq] at e
  fin_cases i
  simp [e.2.2]
  ring

theorem identity_update : HasUpdate identityRows := by
  refine ⟨fun _ _ => 1,fun _ => 0,fun x y e i => ?_⟩
  rw [identityRows_eq] at e
  fin_cases i
  simpa [SpectrumEnds.identity] using e

/-- A single witness for all the properties of the integer construction. -/
structure Realization (P : Rows n r) (d t : Option ℕ) : Prop extends Joint P d t where
  update : HasUpdate P
  integral : ∀ x y : Fin n → ℝ, MatrixStep P x y ↔ Hull P.Step x y
  bits : payload P ≤ lengthBound d t

theorem main_realization (M : ℕ) (t : Option ℕ) (ht : Positive t) :
    Realization (rows M t) (some (M+2)) t :=
  ⟨slack M t ht,rows_update M t,rows_hull M t ht,
    payload_le le_rfl le_rfl (entry_bound M t) (by simp)⟩

end SLC.Spectrum
