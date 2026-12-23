import SLC.Routes.CertRational

/-!
# Finite binary payload and a row-by-row verifier

A word represents a nonnegative denominator and d signed numerators.
The verifier checks a positive denominator and evaluates the original
matrix rows using only integer arithmetic.
-/
namespace SLC.FixedCert
open Isolation Finset

variable {d r b : ℕ} (P : Rows d r) (strict : Fin r → Bool)

abbrev Word (d b : ℕ) := Fin (d+1) → Fin (2 ^ (width d b + 1))

def den (w : Word d b) := (w 0).val

def num (w : Word d b) : Vec d :=
  fun j => ((w j.succ).val : ℤ) - (2 : ℤ)^width d b

def accept (q : ℕ) (x : Vec d) : Bool :=
  decide (0 < q) && decide (∀ i, (q : ℤ) * P.rhs i + margin strict i ≤
    (∑ j, P.A i j * x j) + ∑ j, P.B i j * x j)

theorem accept_iff (q : ℕ) (x : Vec d) :
    accept P strict q x = true ↔ 0 < q ∧ grid P strict q x x := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq,grid,Rows.lhs_eq]

def verify (w : Word d b) : Bool := accept P strict (den w) (num w)

theorem encode {q : ℕ} {x : Vec d}
    (hq : q < 2 ^ width d b) (hx : ∀ j, (x j).natAbs < 2 ^ width d b) :
    ∃ w : Word d b, den w = q ∧ num w = x := by
  let D := 2 ^ width d b
  have bound (j) : (x j + D).toNat < 2 ^ (width d b + 1) := by
    have hj : (x j).natAbs < D := hx j
    rw [pow_succ]
    change _ < D * 2
    omega
  let v (j : Fin d) : Fin (2 ^ (width d b + 1)) := ⟨_,bound j⟩
  have major : q < 2 ^ (width d b + 1) := by rw [pow_succ]; omega
  refine ⟨Fin.cons ⟨q,major⟩ v,rfl,?_⟩
  funext j
  simp only [num,Fin.cons_succ,v]
  have hj : (x j).natAbs < D := hx j
  rw [show (2 : ℤ)^width d b = (D : ℤ) by simp [D]]
  omega

/-- The verifier is sound for any input. The size hypothesis is used only
for the existence of a word of the given length. -/
theorem sound (w : Word d b) (h : verify P strict w = true) :
    ∃ x, mixed P strict x x := by
  exact (rational_iff P strict).mpr ⟨_,_,(accept_iff P strict _ _).mp h⟩

theorem certificate (h : IntegerHull.Box.Height P (2^b)) :
    (∃ x, mixed P strict x x) ↔ ∃ w : Word d b, verify P strict w = true := by
  constructor
  · intro fp
    obtain ⟨q,u,hq,e⟩ := (rational_iff P strict).mp fp
    obtain ⟨m,z,hm,t,small,fit⟩ := shorten P strict h hq e
    obtain ⟨w,hw,hz⟩ := encode small fit
    refine ⟨w,?_⟩
    rw [verify,hw,hz,accept_iff]
    exact ⟨hm,t⟩
  · rintro ⟨w,hw⟩
    exact sound P strict w hw

theorem word_count (d b : ℕ) :
    Fintype.card (Word d b) = 2 ^ ((width d b + 1) * (d+1)) := by
  simp [Word,pow_mul]

end SLC.FixedCert
