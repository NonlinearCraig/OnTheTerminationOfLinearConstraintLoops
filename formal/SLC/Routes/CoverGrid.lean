import SLC.Routes.Cover
import SLC.Routes.CertRational

/-!
# Common-grid runs with mixed strict and weak rows

In numerator coordinates each strict inequality includes an integral
unit of slack. The resulting weak polyhedron admits a rational fixed
point whenever a bounded run exists. Its denominator can change.
-/

namespace SLC.OrbitCover

open Isolation FixedCert Finset

variable {d r q : ℕ} (P : Rows d r) (strict : Fin r → Bool)

private def numerator (q : ℕ) : Rows d r :=
  ⟨P.lhs,fun i => (q : ℤ)*P.rhs i + margin strict i⟩

private theorem cast_edge {x y : Vec d} (h : grid P strict q x y) :
    FE (numerator P strict q) (fun j => (x j : ℚ)) (fun j => (y j : ℚ)) := by
  rw [matrix_iff]
  intro i
  have e := (Int.cast_le (R := ℚ)).mpr (h i)
  rw [Rows.lhs_eq] at e
  simp only [Int.cast_add, Int.cast_sum, Int.cast_mul] at e
  simp only [numerator,Int.cast_add,Int.cast_mul]
  exact e

private theorem shrink {x : Point ℚ d} (hq : 0 < q)
    (h : FE (numerator P strict q) x x) :
    mixed P strict (fun j => x j / q) (fun j => x j / q) := by
  have pos : (0 : ℚ) < q := Nat.cast_pos.mpr hq
  have id (i : Fin r) :
      (q : ℚ) * evaluate (fun j => x j / q) (fun j => x j / q) (P.lhs i) =
        evaluate x x (P.lhs i) := by
    change (q : ℚ) * ((∑ j, (P.A i j : ℚ) * (x j / q)) +
      ∑ j, (P.B i j : ℚ) * (x j / q)) = _
    have cancel (a b : ℚ) : (q : ℚ) * (a * (b / q)) = a * b := by field_simp
    rw [mul_add,mul_sum,mul_sum]
    simp only [cancel]
    rfl
  have z (i : Fin r) : (q : ℚ)*P.rhs i + (margin strict i : ℚ) ≤
      evaluate x x (P.lhs i) := by
    simpa only [numerator,Int.cast_add,Int.cast_mul,Int.cast_natCast] using h i
  constructor
  · intro i
    apply (mul_le_mul_iff_right₀ pos).mp
    rw [id]
    have nonneg : 0 ≤ (margin strict i : ℚ) := by
      unfold margin
      split <;> norm_num
    exact (le_add_of_nonneg_right nonneg).trans (z i)
  · intro i hi
    apply (mul_lt_mul_iff_right₀ pos).mp
    rw [id]
    have positive : 0 < (margin strict i : ℚ) := by simp [margin,hi]
    exact (lt_add_of_pos_right _ positive).trans_le (z i)

/-- Even an infinite subsequence inside a bounded box suffices. -/
theorem grid_returns (hq : 0 < q) {x : ℕ → Vec d}
    (edges : ∀ n, grid P strict q (x n) (x (n+1)))
    (slow : SlowReturns (fun n j => (x n j : ℚ))) :
    ∃ y : Point ℚ d, mixed P strict y y := by
  obtain ⟨y,hy⟩ := fixed_of_returns (numerator P strict q)
    (fun n => cast_edge P strict (edges n)) slow
  exact ⟨_,shrink P strict hq hy⟩

theorem mixed_grid_fixed (hb : Bounded ℚ P) (hq : 0 < q)
    (h : Nontermination (grid P strict q)) :
    ∃ x : Point ℚ d, mixed P strict x x := by
  obtain ⟨B,_,box⟩ := hb
  obtain ⟨_,x,_,path⟩ := h
  refine grid_returns P strict hq path (bounded_returns (B := B*q) ?_)
  intro N
  refine ⟨N,le_rfl,fun j => ?_⟩
  have e := (FixedCert.grid_iff P strict hq _ _).mp (path N)
  have b := (box _ _ e.1 j).1
  have pos : (0 : ℚ) < q := Nat.cast_pos.mpr hq
  rw [abs_div,abs_of_pos pos] at b
  exact (div_le_iff₀ pos).mp b

end SLC.OrbitCover
