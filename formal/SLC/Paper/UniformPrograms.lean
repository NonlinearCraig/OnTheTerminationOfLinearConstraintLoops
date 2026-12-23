import SLC.Paper.UniformBlock
import SLC.Paper.UniformPencil

/-! The two LPs of Lemma 25. The extra variable in the second program
is the common lower bound. Its column consists of the row sums of the
first program. -/

namespace SLC.Uniform
open Matrix Polynomial Saturated
noncomputable section

variable {s b d ℓ : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  (R : Matrix (Fin s) (Fin s) ℤ[X]) (v : Fin s → ℤ)

def phiLP : Program (Option (Fin s)) (Fin s) where
  mat := Matrix.of fun i j => Option.elim i 1 (fun k => R k j)
  rhs := fun i => Option.elim i 1 (fun _ => 0)
  cost := fun j => C (v j)

def etaLP : Program (Option (Fin s)) (Option (Fin s)) where
  mat := Matrix.of fun i j =>
    let a := (phiLP R 0).mat i
    Option.elim j (∑ l, a l) a
  rhs := (phiLP R 0).rhs
  cost := fun j => Option.elim j 1 (fun _ => 0)

theorem phi_sized (hd : Degrees R d) (hh : Heights R (2^b))
    (hv : ∀ j, |v j| ≤ (2 : ℤ)^b) : (phiLP R v).Sized d b := by
  constructor
  · intro i j
    cases i with
    | none => exact Size.one _ (Nat.pow_pos (by decide))
    | some i => exact ⟨hd i j, hh i j⟩
  · intro i
    cases i with
    | none => exact Size.one _ (Nat.pow_pos (by decide))
    | some i => exact Size.zero _ _
  · exact fun j => Size.C _ (by simpa using hv j)

theorem eta_sized (hd : Degrees R d) (hh : Heights R (2^b)) (hs : s ≤ 2^ℓ) :
    (etaLP R).Sized d (ℓ+b) := by
  have h := phi_sized R 0 hd hh (fun j => by simp)
  constructor
  · intro i j
    cases j with
    | none =>
      apply (size_sum (h.mat i)).mono le_rfl
      rw [pow_add]
      exact Nat.mul_le_mul_right _ hs
    | some j => exact (h.mat i j).grow le_rfl (Nat.le_add_left _ _)
  · exact fun i => (h.rhs i).grow le_rfl (Nat.le_add_left _ _)
  · intro j
    cases j with
    | none => exact Size.one _ (Nat.pow_pos (by decide))
    | some j => exact Size.zero _ _

theorem programs_sized {K : Matrix (Fin s) (Fin s) ℚ[X]} {h : ℚ[X]}
    {c : ℚ} {U : Matrix (Fin s) (Fin s) ℤ[X]} {a : ℤ[X]} {w : ℕ}
    (p : Normalization K h c U a d (2^b)) (hv : ∀ j, |v j| ≤ (2 : ℤ)^w)
    (hs : s ≤ 2^ℓ) :
    (phiLP (Q U a) v).Sized d (b+w) ∧ (etaLP (Q U a)).Sized d (ℓ+b) := by
  refine ⟨phi_sized _ _ p.complement_degree ?_ ?_,
    eta_sized _ p.complement_degree p.complement_height hs⟩
  · exact fun i j => (p.complement_height i j).mono
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  · exact fun j => (hv j).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))

variable (f : ℤ[X] →+* F)

def Program.Feasible {I J : Type} [Fintype J] (P : Program I J) (f : ℤ[X] →+* F)
    (x : J → F) := (∀ j, 0 ≤ x j) ∧ ∀ i, (f ∘ P.mat i) ⬝ᵥ x = f (P.rhs i)

omit [IsStrictOrderedRing F] in
theorem phi_feasible (x : Fin s → F) :
    (phiLP R v).Feasible f x ↔
      (∀ j, 0 ≤ x j) ∧ R.map f *ᵥ x = 0 ∧ ∑ j, x j = 1 := by
  constructor
  · rintro ⟨nn,h⟩
    refine ⟨nn,funext fun i => ?_,?_⟩
    · simpa [phiLP,mulVec,dotProduct] using h (some i)
    · simpa [phiLP,dotProduct] using h none
  · rintro ⟨nn,h,su⟩
    refine ⟨nn,fun i => ?_⟩
    cases i with
    | none => simpa [phiLP,dotProduct] using su
    | some i => simpa [phiLP,mulVec,dotProduct] using congrFun h i

def shifted (y : Option (Fin s) → F) (j : Fin s) := y (some j) + y none

omit [IsStrictOrderedRing F] [LinearOrder F] in
theorem shifted_row (i : Option (Fin s)) (y : Option (Fin s) → F) :
    (f ∘ (etaLP R).mat i) ⬝ᵥ y = (f ∘ (phiLP R 0).mat i) ⬝ᵥ shifted y := by
  simp only [etaLP,Matrix.of_apply,dotProduct,Fintype.sum_option,Function.comp_apply,
    Option.elim_some,Option.elim_none,shifted,mul_add,Finset.sum_add_distrib,map_sum,Finset.sum_mul]
  rw [add_comm]

theorem eta_feasible (y : Option (Fin s) → F) :
    (etaLP R).Feasible f y ↔
      (phiLP R 0).Feasible f (shifted y) ∧ 0 ≤ y none ∧ ∀ j, y none ≤ shifted y j := by
  constructor
  · rintro ⟨nn,h⟩
    refine ⟨⟨fun j => add_nonneg (nn _) (nn _),fun i => ?_⟩,nn _,fun j => ?_⟩
    · rw [← shifted_row]; exact h i
    · exact le_add_of_nonneg_left (nn _)
  · rintro ⟨⟨_,h⟩,nn,le⟩
    refine ⟨?_,fun i => ?_⟩
    · rintro (_|j)
      · exact nn
      · exact nonneg_of_le_add_left (le j)
    · rw [shifted_row]; exact h i

omit [IsStrictOrderedRing F] [LinearOrder F] in
theorem eta_value (y : Option (Fin s) → F) :
    (f ∘ (etaLP R).cost) ⬝ᵥ y = y none := by
  simp [etaLP,dotProduct,Fintype.sum_option]

theorem eta_represent (x : Fin s → F) (a : F) (ha : 0 ≤ a)
    (hx : (phiLP R 0).Feasible f x) (hl : ∀ j, a ≤ x j) :
    ∃ y, (etaLP R).Feasible f y ∧ shifted y = x ∧ (f ∘ (etaLP R).cost) ⬝ᵥ y = a := by
  let y (j : Option (Fin s)) := Option.elim j a (fun i => x i - a)
  have e : shifted y = x := funext fun j => sub_add_cancel _ _
  refine ⟨y,?_,e,eta_value _ _ _⟩
  rw [eta_feasible,e]
  exact ⟨hx,ha,hl⟩

end
end SLC.Uniform
