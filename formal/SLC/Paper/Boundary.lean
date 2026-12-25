import SLC.Paper.DualMatrix
import Mathlib.Tactic.Linarith

/-!
# Example 23. Two different failures of testing a single boundary fiber

The rows are written as scalar expressions to display the two pencil equations.
Evaluation at zero is the constant coefficient and evaluation at one uses
the same coefficient sum as the runtime certificate in Proposition 18.
-/

namespace SLC.Boundary
open Polynomial SLC.Dual
noncomputable section

variable {K : Type} [Field K]

/-- The runtime polynomial kernel consists precisely of the diagonal. -/
theorem runtime_kernel (p q : K[X]) :
    (1 - X) * p + (X - 1) * q = 0 ↔ p = q := by
  have nz : (1 - X : K[X]) ≠ 0 := by
    intro h
    have u := congrArg (fun r : K[X] => r.coeff 0) h
    simp [coeff_sub] at u
  rw [show (1 - X) * p + (X - 1) * q = (1 - X) * (p - q) by ring,
    mul_eq_zero, or_iff_right nz, sub_eq_zero]

/-- The objective at one vanishes for every polynomial solution. -/
theorem runtime_objective {p q : K[X]}
    (h : (1 - X) * p + (X - 1) * q = 0) : atOne p - atOne q = 0 :=
  sub_eq_zero.mpr (congrArg atOne ((runtime_kernel p q).mp h))

/-- Exactly the diagonal extends across the exceptional point. -/
theorem runtime_extendible (a b : K) :
    (∃ p q : K[X], (1 - X) * p + (X - 1) * q = 0 ∧ atOne p = a ∧ atOne q = b) ↔
      a = b := by
  constructor
  · rintro ⟨p, q, h, rfl, rfl⟩
    exact sub_eq_zero.mp (runtime_objective h)
  · rintro rfl
    have evalC : atOne (C a) = a := Polynomial.sum_C_index rfl
    exact ⟨C a, C a, (runtime_kernel _ _).mpr rfl, evalC, evalC⟩

/-- The second pencil has rank one everywhere, since the middle column is one. -/
theorem ranking_surjective (t y : K) :
    ∃ a b c : K, t * a + b - t * c = y :=
  ⟨0, y, 0, by simp⟩

/-- The polynomial (1, -X, 0) extends the first unit vector at zero. -/
theorem ranking_extension :
    ∃ p q r : K[X], X * p + q - X * r = 0 ∧
      p.coeff 0 = 1 ∧ q.coeff 0 = 0 ∧ r.coeff 0 = 0 :=
  ⟨1, -X, 0, by simp, by simp, by simp [coeff_neg], by simp⟩

private theorem shift (p : K[X]) : (X * p).coeff 1 = p.coeff 0 := by
  have add (f g : K[X]) (n : ℕ) : (f + g).coeff n = f.coeff n + g.coeff n := by
    cases f
    cases g
    rfl
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, add, hp, hq, add]
  | monomial n a => simp [coeff_monomial, Finsupp.single_apply, eq_comm]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- Direct coefficient obstruction. The linear coefficient of the middle
entry is the negative of the objective at zero. -/
theorem ranking_coeff {p q r : K[X]} (h : X * p + q - X * r = 0)
    (hq : 0 ≤ q.coeff 1) : p.coeff 0 - r.coeff 0 ≤ 0 := by
  have eq : q = X * r - X * p := by
    exact eq_sub_of_add_eq (by rw [add_comm]; exact sub_eq_zero.mp h)
  rw [eq, coeff_sub, shift, shift] at hq
  linarith

/-- The positive fibers even contain strictly positive kernel vectors. -/
theorem ranking_interior {t : K} (ht : 0 < t) :
    ∃ a b c : K, 0 < a ∧ 0 < b ∧ 0 < c ∧ t * a + b - t * c = 0 :=
  ⟨1, t, 2, one_pos, ht, by norm_num, by ring⟩

/-- At one the positive vector (2, 1) passes the pointwise runtime test,
but it is not the value of any polynomial kernel vector. -/
theorem runtime_boundary :
    (0 : K) < 2 ∧ (0 : K) < 1 ∧
    (1 - (1 : K)) * 2 + (1 - 1) * 1 = 0 ∧ (0 : K) < 2 - 1 ∧
    ¬ ∃ p q : K[X], (1 - X) * p + (X - 1) * q = 0 ∧ atOne p = 2 ∧ atOne q = 1 := by
  rw [runtime_extendible]
  norm_num

/-- Nonnegativity of just the middle entry already forces a nonpositive
ranking objective throughout the positive half-line. -/
theorem ranking_positive {t a b c : K} (ht : 0 < t) (hb : 0 ≤ b)
    (h : t * a + b - t * c = 0) :
    a - c = -b / t ∧ a - c ≤ 0 := by
  have eq : a - c = -b / t := (eq_div_iff ht.ne').mpr (by linarith)
  exact ⟨eq, eq.trans_le (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) ht.le)⟩

/-- At zero, the normalized nonnegative vector e₁ extends polynomially and
has objective one. At every positive parameter the optimal value is zero,
attained by the normalized vector (1/2, 0, 1/2). -/
theorem ranking_boundary :
    (∃ p q r : K[X], X * p + q - X * r = 0 ∧
      p.coeff 0 = 1 ∧ q.coeff 0 = 0 ∧ r.coeff 0 = 0 ∧ 0 < p.coeff 0 - r.coeff 0) ∧
    ∀ t : K, 0 < t →
      (∀ a b c : K, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 →
        t * a + b - t * c = 0 → a - c ≤ 0) ∧
      ∃ a b c : K, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
        t * a + b - t * c = 0 ∧ a - c = 0 := by
  constructor
  · obtain ⟨p, q, r, h, hp, hq, hr⟩ := ranking_extension (K := K)
    exact ⟨p, q, r, h, hp, hq, hr, by rw [hp, hr, sub_zero]; exact one_pos⟩
  · intro t ht
    refine ⟨fun a b c _ hb _ _ h => (ranking_positive ht hb h).2, ?_⟩
    exact ⟨1 / 2, 0, 1 / 2, by norm_num, le_rfl, by norm_num, by norm_num, by ring, sub_self _⟩

end
end SLC.Boundary
