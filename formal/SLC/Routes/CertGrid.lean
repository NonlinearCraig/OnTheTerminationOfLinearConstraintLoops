import SLC.Branching.Short
import SLC.Paper.Isolation

/-!
# A shared denominator for a rational fixed point, including strict rows

Rows marked strict gain a unit of slack on the numerator grid. The
homogeneous denominator is another unknown, so the bound is independent
of the number of rows.
-/

namespace SLC.FixedCert
open Isolation Finset Branching.Short

variable {d r b : ℕ} (P : Rows d r) (strict : Fin r → Bool)

def margin (i : Fin r) : ℤ := if strict i then 1 else 0

def grid (q : ℕ) (x y : Vec d) : Prop :=
  ∀ i, (q : ℤ) * P.rhs i + margin strict i ≤ P.lhs i (x,y)

def width (d b : ℕ) := bits (d+1) (b+1)

private def coefficients : Option (Fin r) → Vec (d+1)
  | none => Fin.cons 1 (0 : Vec d)
  | some i => Fin.cons (-P.rhs i) (fun j => P.A i j + P.B i j)

private def threshold : Option (Fin r) → ℤ
  | none => 1
  | some i => margin strict i

private theorem homogeneous (x : Vec (d+1)) :
    Good (coefficients P) (threshold strict) x ↔ 1 ≤ x 0 ∧
      ∀ i, x 0 * P.rhs i + margin strict i ≤ P.lhs i (Fin.tail x,Fin.tail x) := by
  have base : (∑ j, coefficients P none j * x j) = x 0 := by
    rw [Fin.sum_univ_succ]
    simp [coefficients]
  have eq (i : Fin r) : (∑ j, coefficients P (some i) j * x j) =
      -(x 0 * P.rhs i) + P.lhs i (Fin.tail x,Fin.tail x) := by
    rw [Fin.sum_univ_succ,Rows.lhs_eq]
    simp only [coefficients,Fin.cons_zero,Fin.cons_succ,add_mul,sum_add_distrib,
      neg_mul,mul_comm (P.rhs i)]
    rfl
  constructor
  · intro h
    refine ⟨by simpa only [threshold,base] using h none,fun i => ?_⟩
    have t := h (some i)
    rw [eq] at t
    change margin strict i ≤ _ at t
    omega
  · rintro ⟨a,s⟩ (_|i)
    · exact base.symm ▸ a
    · rw [eq]
      change margin strict i ≤ _
      have := s i
      omega

theorem shorten (h : IntegerHull.Box.Height P (2^b)) {q : ℕ} (hq : 0 < q)
    {u : Vec d} (e : grid P strict q u u) :
    ∃ (m : ℕ) (z : Vec d), 0 < m ∧ grid P strict m z z ∧
      m < 2 ^ width d b ∧ ∀ j, (z j).natAbs < 2 ^ width d b := by
  have pos : 0 < (2 : ℕ)^b := Nat.pow_pos (by decide)
  have ha (i : Option (Fin r)) (j : Fin (d+1)) :
      (coefficients P i j).natAbs ≤ 2^(b+1) := by
    rw [pow_succ]
    cases i with
    | none =>
      cases j using Fin.cases <;> simp [coefficients]
      omega
    | some i =>
      cases j using Fin.cases with
      | zero =>
        have := (h i).1
        simp [coefficients]
        omega
      | succ j =>
        have l := (h i).2.1 j
        have k := (h i).2.2 j
        simp [coefficients]
        omega
  have hc (i : Option (Fin r)) : (threshold strict i).natAbs ≤ 2^(b+1) := by
    cases i with
    | none => simp [threshold,pow_succ]; omega
    | some i =>
      cases test : strict i <;> simp [threshold,margin,test,pow_succ]
      omega
  have sat : ∃ x, Good (coefficients P) (threshold strict) x := by
    refine ⟨Fin.cons (q : ℤ) u,(homogeneous P strict _).mpr ?_⟩
    simp only [Fin.cons_zero,Fin.tail_cons]
    exact ⟨by omega,e⟩
  obtain ⟨x,hx,fit⟩ := integer _ _ ha hc sat
  obtain ⟨a,s⟩ := (homogeneous P strict x).mp hx
  refine ⟨(x 0).toNat,Fin.tail x,by omega,?_,?_,fun j => fit j.succ⟩
  · unfold grid
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ x 0)]
    exact s
  · have := fit 0
    unfold width
    omega

end SLC.FixedCert
