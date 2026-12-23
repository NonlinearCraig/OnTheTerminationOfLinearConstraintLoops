import SLC.Routes.CertGrid

/-! # Passing between strict grid rows and rational transitions -/
namespace SLC.FixedCert
open Isolation Finset

variable {d r : ℕ} (P : Rows d r) (strict : Fin r → Bool)

def mixed (x y : Point ℚ d) : Prop :=
  FE P x y ∧ ∀ i, strict i = true → (P.rhs i : ℚ) < evaluate x y (P.lhs i)

theorem grid_iff {q : ℕ} (hq : 0 < q) (u v : Vec d) :
    grid P strict q u v ↔
      mixed P strict (fun j => (u j : ℚ) / q) (fun j => (v j : ℚ) / q) := by
  have pos : 0 < (q : ℚ) := by exact_mod_cast hq
  have eval (i : Fin r) :
      evaluate (fun j => (u j : ℚ) / q) (fun j => (v j : ℚ) / q) (P.lhs i) =
        (P.lhs i (u,v) : ℚ) / q := by
    change (∑ j, (P.A i j : ℚ) * (u j / (q : ℚ))) +
      (∑ j, (P.B i j : ℚ) * (v j / (q : ℚ))) = _
    rw [P.lhs_eq]
    simp only [div_eq_mul_inv,mul_assoc,add_mul,sum_mul,Int.cast_add,Int.cast_sum,Int.cast_mul]
  unfold mixed FE
  simp only [eval,lt_div_iff₀ pos,le_div_iff₀ pos,mul_comm _ (q : ℚ)]
  constructor
  · intro h
    constructor
    · intro i
      have base : (q : ℤ) * P.rhs i ≤ P.lhs i (u,v) := by
        have := h i
        unfold margin at this
        split at this <;> omega
      exact_mod_cast base
    · intro i hi
      have base : (q : ℤ) * P.rhs i < P.lhs i (u,v) := by
        have t := h i
        simp only [margin,hi,if_true] at t
        omega
      exact_mod_cast base
  · rintro ⟨weak,str⟩ i
    cases hi : strict i with
    | false =>
      simp only [margin,hi,Bool.false_eq_true,if_false,add_zero]
      exact_mod_cast weak i
    | true =>
      have base : (q : ℤ) * P.rhs i < P.lhs i (u,v) := by exact_mod_cast str i hi
      simp only [margin,hi,if_true]
      omega

theorem rational_iff :
    (∃ x, mixed P strict x x) ↔ ∃ (q : ℕ) (u : Vec d), 0 < q ∧ grid P strict q u u := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨q,hq,h⟩ := IntegerHull.commonDen x
    choose u hu using h
    have de : (fun j => (u j : ℚ) / q) = x := by
      funext j
      rw [hu, mul_comm,mul_div_cancel_right₀]
      exact_mod_cast hq.ne'
    exact ⟨q,u,hq,(grid_iff P strict hq u u).mpr (by rw [de]; exact hx)⟩
  · rintro ⟨q,u,hq,h⟩
    exact ⟨_,(grid_iff P strict hq u u).mp h⟩

end SLC.FixedCert
