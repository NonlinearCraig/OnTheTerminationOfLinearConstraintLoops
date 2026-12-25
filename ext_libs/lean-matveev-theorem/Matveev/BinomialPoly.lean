module

public import Matveev.Baker.Extraction
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Baker's binomial polynomials

Blueprint C1 (Baker, *Transcendental Number Theory*, Ch. 3, §2 and Lemma 1). For `k ≥ 0` let

`Δ(x; k) = (x + 1)(x + 2) ⋯ (x + k) / k!`        (`binomPoly`),

so `Δ(x; k) = C(x + k, k)` for `x ∈ ℕ`, and let `Δ(x; k, l, m)` be the `m`-th Hasse derivative
`(1/m!) (d/dx)^m Δ(x; k)^l` (`binomDelta`). Equivalently, `Δ(x; k, l, m)` is the coefficient of
`X^m` in `Δ(X + x; k)^l` (`binomDelta_eq_coeff`). We prove:

* `exists_pow_mul_binomDelta_eq`: for `x ∈ ℕ` and any common multiple `V` of `x+1, …, x+k`,
  `V^m Δ(x; k, l, m)` is a natural number. (Baker takes `V = lcm(x+1, …, x+k)`.)
* `norm_binomDelta_le`: for every complex `z`, `|Δ(z; k, l, m)| ≤ 2^{(⌈|z|⌉ + k + 1) l}`.

The integrality comes from `Δ(X + x; k) = C(x+k, k) ∏_{i ≤ k} (1 + X/(x+i))`: after
`X ↦ V X` every factor has integer coefficients. The bound comes from comparing coefficients
with `∏ (X + |z| + i)`.

The bound for `lcm(x+1, …, x+k)` (the rest of Baker's Lemma 1) is the next step.
-/

@[expose] public section

open Polynomial Finset

namespace Matveev

variable (R : Type*) [Field R]

/-- Baker's binomial polynomial `Δ(X; k) = (X + 1) ⋯ (X + k) / k!`. -/
noncomputable def binomPoly (k : ℕ) : R[X] :=
  C ((k.factorial : R)⁻¹) * ∏ i ∈ range k, (X + C ((i : R) + 1))

/-- `Δ(x; k, l, m)`: the `m`-th Hasse derivative of `Δ(X; k)^l` at `x`, that is
`(1/m!) (d/dx)^m Δ(x; k)^l`. -/
noncomputable def binomDelta (k l m : ℕ) (x : R) : R :=
  (hasseDeriv m (binomPoly R k ^ l)).eval x

variable {R}

/-- `Δ(x; k, l, m)` is the coefficient of `X^m` in `Δ(X + x; k)^l`. -/
lemma binomDelta_eq_coeff (k l m : ℕ) (x : R) :
    binomDelta R k l m x = (taylor x (binomPoly R k) ^ l).coeff m := by
  rw [binomDelta, ← taylor_coeff, taylor_pow]

/-- `Δ(X + x; k) = (1/k!) ∏_{i < k} (X + (x + i + 1))`. -/
lemma taylor_binomPoly (k : ℕ) (x : R) :
    taylor x (binomPoly R k) = C ((k.factorial : R)⁻¹) * ∏ i ∈ range k, (X + C (x + i + 1)) := by
  rw [binomPoly, taylor_mul, taylor_C]
  congr 1
  rw [← taylorAlgHom_apply, map_prod]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [taylorAlgHom_apply, taylor_apply, add_comp, X_comp, C_comp, add_assoc, ← C_add]
  ring_nf

variable [CharZero R]

/-- `(1/k!) ∏_{i < k} (x + i + 1) = C(x + k, k)` for `x ∈ ℕ`. -/
lemma inv_factorial_mul_prod (k x : ℕ) :
    ((k.factorial : R))⁻¹ * ∏ i ∈ range k, ((x : R) + i + 1) = ((x + k).choose k : R) := by
  have h := Nat.ascFactorial_eq_factorial_mul_choose x k
  rw [Nat.ascFactorial_eq_prod_range] at h
  have h' : (∏ i ∈ range k, ((x : R) + i + 1)) = (k.factorial : R) * ((x + k).choose k : R) := by
    have := congrArg (fun n : ℕ ↦ (n : R)) h
    push_cast at this
    rw [← this]
    exact prod_congr rfl fun i _ ↦ by ring
  rw [h', ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]

/-- `Δ(x; k) = C(x + k, k)` for `x ∈ ℕ`. -/
lemma eval_binomPoly_natCast (k x : ℕ) :
    (binomPoly R k).eval (x : R) = ((x + k).choose k : R) := by
  rw [binomPoly, eval_mul, eval_C, eval_prod, ← inv_factorial_mul_prod]
  congr 1
  refine prod_congr rfl fun i _ ↦ ?_
  simp only [eval_add, eval_X, eval_C]
  ring

omit [CharZero R] in
/-- Scaling the variable: `a^m [X^m] ∏ (1 + c_j X) = [X^m] ∏ (1 + a c_j X)`. -/
lemma pow_mul_coeff_prod_one_add (a : R) (s : Multiset R) (m : ℕ) :
    a ^ m * ((s.map fun c ↦ 1 + C c * X).prod).coeff m =
      ((s.map fun c ↦ 1 + C (a * c) * X).prod).coeff m := by
  induction s using Multiset.induction_on generalizing m with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs with h <;> simp [h]
  | cons c s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, add_mul, one_mul, coeff_add, mul_assoc,
      coeff_C_mul]
    cases m with
    | zero => simpa using ih 0
    | succ m =>
      rw [coeff_X_mul, coeff_X_mul, mul_add, ih, ← ih m, pow_succ]
      ring

/-- The natural number `V^m Δ(x; k, l, m)` (for a common multiple `V` of `x+1, …, x+k`), given
explicitly as `C(x+k, k)^l · [X^m] ∏_{i<k} (1 + (V/(x+i+1)) X)^l`. It does not depend on the
field (`pow_mul_binomDelta_eq_binomNat`). -/
noncomputable def binomNat (k l m x V : ℕ) : ℕ :=
  (x + k).choose k ^ l *
    ((∏ i ∈ range k, (1 + Polynomial.C (V / (x + i + 1)) * X : ℕ[X])) ^ l).coeff m

/-- **Integrality** (Baker, Ch. 3, Lemma 1, first part). For `x ∈ ℕ` and any common multiple
`V` of `x+1, …, x+k`, `V^m Δ(x; k, l, m)` is the natural number `binomNat k l m x V`, in every
field of characteristic zero. -/
theorem pow_mul_binomDelta_eq_binomNat (k l m x V : ℕ) (hV : ∀ i < k, x + i + 1 ∣ V) :
    (V : R) ^ m * binomDelta R k l m x = binomNat k l m x V := by
  classical
  set s : Multiset R := (range k).val.map fun i : ℕ ↦ ((x : R) + i + 1)⁻¹ with hs
  have hne : ∀ i : ℕ, ((x : R) + i + 1) ≠ 0 := fun i ↦ by
    have : ((x + i + 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    push_cast at this
    exact this
  -- `Δ(X + x; k) = C(x+k, k) ∏ (1 + X/(x+i+1))`
  have hfac : ∀ i : ℕ, X + C ((x : R) + i + 1) =
      C ((x : R) + i + 1) * (1 + C (((x : R) + i + 1)⁻¹) * X) := fun i ↦ by
    rw [mul_add, mul_one, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (hne i), C_1, one_mul, add_comm]
  have htaylor : taylor (x : R) (binomPoly R k) =
      C ((x + k).choose k : R) * (s.map fun c ↦ 1 + C c * X).prod := by
    rw [taylor_binomPoly, prod_congr rfl (fun i _ ↦ hfac i), prod_mul_distrib, ← map_prod,
      ← mul_assoc, ← C_mul, inv_factorial_mul_prod, hs, Multiset.map_map, ← prod_eq_multiset_prod]
    rfl
  -- the integer coefficients `u_i = V / (x + i + 1)`
  have hu : ∀ i ∈ range k, (V : R) * ((x : R) + i + 1)⁻¹ = ((V / (x + i + 1) : ℕ) : R) :=
    fun i hi ↦ by
      rw [Nat.cast_div (hV i (mem_range.mp hi)) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))]
      push_cast
      ring
  rw [binomNat, binomDelta_eq_coeff, htaylor, mul_pow, ← C_pow, coeff_C_mul]
  have hmul : (s.map fun c ↦ 1 + C c * X).prod ^ l =
      ((l • s).map fun c ↦ 1 + C c * X).prod := by
    rw [Multiset.map_nsmul, Multiset.prod_nsmul]
  rw [hmul, mul_left_comm, pow_mul_coeff_prod_one_add]
  have hprod : ((l • s).map fun c ↦ 1 + C ((V : R) * c) * X).prod =
      (∏ i ∈ range k, (1 + C ((V / (x + i + 1) : ℕ) : R) * X)) ^ l := by
    rw [Multiset.map_nsmul, Multiset.prod_nsmul, hs, Multiset.map_map, prod_eq_multiset_prod]
    congr 2
    refine Multiset.map_congr rfl fun i hi ↦ ?_
    simp only [Function.comp_apply]
    rw [hu i (by simpa using hi)]
  have hmap : (∏ i ∈ range k, (1 + C ((V / (x + i + 1) : ℕ) : R) * X)) ^ l =
      Polynomial.map (Nat.castRingHom R)
        ((∏ i ∈ range k, (1 + Polynomial.C (V / (x + i + 1)) * X : ℕ[X])) ^ l) := by
    simp [Polynomial.map_prod]
  rw [hprod, hmap, coeff_map]
  push_cast
  rfl

/-- `V^m Δ(x; k, l, m)` is a natural number. -/
theorem exists_pow_mul_binomDelta_eq (k l m x V : ℕ) (hV : ∀ i < k, x + i + 1 ∣ V) :
    ∃ n : ℕ, (V : R) ^ m * binomDelta R k l m x = n :=
  ⟨_, pow_mul_binomDelta_eq_binomNat k l m x V hV⟩

/-- **Size** (Baker, Ch. 3, Lemma 1, second part, for complex arguments). For every `z ∈ ℂ`,
`|Δ(z; k, l, m)| ≤ 2^{(⌈|z|⌉ + k + 1) l}`. -/
theorem norm_binomDelta_le (k l m : ℕ) (z : ℂ) :
    ‖binomDelta ℂ k l m z‖ ≤ 2 ^ ((⌈‖z‖⌉₊ + k + 1) * l) := by
  classical
  set Y := ⌈‖z‖⌉₊
  -- `Δ(X + z; k)^l = (1/k!)^l ∏ (X − (−(z + i + 1)))` over `l` copies of `0, …, k−1`
  set t : Multiset ℂ := l • (range k).val.map fun i : ℕ ↦ -(z + i + 1) with ht
  have hpoly : taylor z (binomPoly ℂ k) ^ l =
      C (((k.factorial : ℂ))⁻¹ ^ l) * (t.map fun a ↦ X - C a).prod := by
    rw [taylor_binomPoly, mul_pow, C_pow, ht, Multiset.map_nsmul, Multiset.prod_nsmul,
      Multiset.map_map, ← prod_eq_multiset_prod]
    congr 2
    refine prod_congr rfl fun i _ ↦ ?_
    simp [sub_eq_add_neg]
  rw [binomDelta_eq_coeff, hpoly, coeff_C_mul, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
  have hcoeff := Baker.norm_coeff_prod_X_sub_C_le t m
  have hprod : (t.map fun a ↦ 1 + ‖a‖).prod ≤ ((k.factorial : ℝ) * 2 ^ (Y + 1 + k)) ^ l := by
    rw [ht, Multiset.map_nsmul, Multiset.prod_nsmul, Multiset.map_map, ← prod_eq_multiset_prod]
    refine pow_le_pow_left₀ (prod_nonneg fun _ _ ↦ by simp only [Function.comp_apply]; positivity)
      ?_ _
    have h1 : ∀ i ∈ range k, (Function.comp (fun a : ℂ ↦ 1 + ‖a‖) fun i : ℕ ↦ -(z + i + 1)) i ≤
        ((Y + 2 + i : ℕ) : ℝ) := fun i _ ↦ by
      simp only [Function.comp_apply, norm_neg]
      have hz : ‖z‖ ≤ Y := Nat.le_ceil _
      have := norm_add_le z ((i : ℂ) + 1)
      have h2 : ‖(i : ℂ) + 1‖ = i + 1 := by
        rw [show (i : ℂ) + 1 = ((i + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
        push_cast; ring
      push_cast
      rw [show z + (i : ℂ) + 1 = z + ((i : ℂ) + 1) by ring]
      linarith
    refine (prod_le_prod₀ (fun _ _ ↦ by simp only [Function.comp_apply]; positivity) h1).trans ?_
    have hasc := Nat.ascFactorial_eq_factorial_mul_choose (Y + 1) k
    rw [Nat.ascFactorial_eq_prod_range] at hasc
    have hch : ((Y + 1 + k).choose k : ℝ) ≤ 2 ^ (Y + 1 + k) := by
      exact_mod_cast Nat.choose_le_two_pow _ _
    calc ∏ i ∈ range k, ((Y + 2 + i : ℕ) : ℝ) = (((Y + 1 + 1).ascFactorial k : ℕ) : ℝ) := by
          rw [Nat.ascFactorial_eq_prod_range]; push_cast; exact prod_congr rfl fun i _ ↦ by ring
      _ = (k.factorial : ℝ) * ((Y + 1 + k).choose k : ℝ) := by
          rw [Nat.ascFactorial_eq_factorial_mul_choose]; push_cast; ring
      _ ≤ (k.factorial : ℝ) * 2 ^ (Y + 1 + k) := by gcongr
  have hk : (0 : ℝ) < k.factorial := by positivity
  calc ((k.factorial : ℝ))⁻¹ ^ l * ‖((t.map fun a ↦ X - C a).prod).coeff m‖
      ≤ ((k.factorial : ℝ))⁻¹ ^ l * ((k.factorial : ℝ) * 2 ^ (Y + 1 + k)) ^ l := by
        gcongr; exact hcoeff.trans hprod
    _ = 2 ^ ((Y + k + 1) * l) := by
        rw [← mul_pow, ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul, ← pow_mul]
        congr 2
        ring

/-- `binomNat k l m x V ≤ V^m 2^{(x + k + 1) l}`. -/
theorem binomNat_le (k l m x V : ℕ) (hV : ∀ i < k, x + i + 1 ∣ V) :
    (binomNat k l m x V : ℝ) ≤ (V : ℝ) ^ m * 2 ^ ((x + k + 1) * l) := by
  have h := pow_mul_binomDelta_eq_binomNat (R := ℂ) k l m x V hV
  have h2 := norm_binomDelta_le k l m (x : ℂ)
  rw [Complex.norm_natCast, Nat.ceil_natCast] at h2
  have h3 : ‖((binomNat k l m x V : ℕ) : ℂ)‖ = binomNat k l m x V := Complex.norm_natCast _
  rw [← h, norm_mul, norm_pow, Complex.norm_natCast] at h3
  rw [← h3]
  gcongr

end Matveev
