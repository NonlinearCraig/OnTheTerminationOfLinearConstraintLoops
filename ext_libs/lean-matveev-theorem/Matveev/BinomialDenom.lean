module

public import Matveev.BinomialPoly
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Int.GCD

/-!
# Denominators of Baker's binomial polynomial at the points `l/k`

Blueprint C9b. At `z = l/k + a` (with `k = 2^e`)

`Δ(l/k + a; h) = ∏_{i<h} (l + (a+i+1) k) / (k^h h!)`.

Dividing by `h!` would cost `h log h`, which is not linear in `h ≍ log B`. But the **odd part**
`Q` of `h!` divides `∏_{i<h} (l + (c+i) k)` because `k` is invertible modulo `Q`: pick `y` with
`k y ≡ l (mod Q)`; then the product is `≡ k^h ∏ (y + c + i) = k^h (y+c)^{(h)}`, a multiple of
`h!` (`oddFact_dvd_prod`). Hence

`k^h 2^{v₂(h!)} Δ(l/k + a; h) = binomNum e l a h ∈ ℕ`   (`cleared_binomPoly`),

with `2^{v₂(h!)} ≤ 2^h` (`twoFact_le`) and
`binomNum ≤ k^h 2^h 2^{⌈l/k + a⌉ + h + 1}` (`binomNum_le`).
-/

@[expose] public section

open Finset Polynomial

namespace Matveev

/-- If `Q ∣ h!` and `k` is coprime to `Q`, then `Q ∣ ∏_{i<h} (l + (c+i) k)`. -/
theorem dvd_prod_arith {Q k h : ℕ} (l c : ℕ) (hQ : Q ∣ h.factorial) (hQk : Nat.Coprime k Q) :
    Q ∣ ∏ i ∈ range h, (l + (c + i) * k) := by
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    exact Nat.factorial_ne_zero h (Nat.eq_zero_of_zero_dvd hQ)
  obtain ⟨y, -, hy⟩ := Nat.exists_mul_mod_eq_of_coprime l hQk hQ0
  have e1 : (∏ i ∈ range h, (l + (c + i) * k)) % Q =
      (∏ i ∈ range h, (k * y + (c + i) * k)) % Q := by
    rw [Finset.prod_nat_mod, Finset.prod_nat_mod (f := fun i ↦ k * y + (c + i) * k)]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Nat.add_mod, ← hy, ← Nat.add_mod]
  have e2 : ∏ i ∈ range h, (k * y + (c + i) * k) = k ^ h * (y + c).ascFactorial h := by
    calc ∏ i ∈ range h, (k * y + (c + i) * k) = ∏ i ∈ range h, (k * (y + c + i)) :=
          Finset.prod_congr rfl fun i _ ↦ by ring
      _ = k ^ h * ∏ i ∈ range h, (y + c + i) := by rw [prod_mul_distrib, prod_const, card_range]
      _ = _ := by rw [Nat.ascFactorial_eq_prod_range]
  have hdvd : Q ∣ k ^ h * (y + c).ascFactorial h :=
    hQ.trans ((Nat.factorial_dvd_ascFactorial _ _).trans (dvd_mul_left _ _))
  rw [Nat.dvd_iff_mod_eq_zero] at hdvd ⊢
  rw [e1, e2, hdvd]

/-- `2^{v₂(h!)}`. -/
def twoFact (h : ℕ) : ℕ := 2 ^ (h.factorial.factorization 2)

/-- The odd part `h! / 2^{v₂(h!)}` of `h!`. -/
def oddFact (h : ℕ) : ℕ := h.factorial / 2 ^ (h.factorial.factorization 2)

lemma twoFact_mul_oddFact (h : ℕ) : twoFact h * oddFact h = h.factorial :=
  Nat.ordProj_mul_ordCompl_eq_self _ _

lemma oddFact_pos (h : ℕ) : 0 < oddFact h :=
  Nat.pos_of_ne_zero fun h0 ↦ Nat.factorial_ne_zero h (by
    rw [← twoFact_mul_oddFact, h0, mul_zero])

lemma twoFact_pos (h : ℕ) : 0 < twoFact h := Nat.two_pow_pos _

/-- `2^{v₂(h!)} ≤ 2^h` (Legendre). -/
lemma twoFact_le (h : ℕ) : twoFact h ≤ 2 ^ h :=
  Nat.pow_le_pow_right two_pos (by
    simpa using Nat.factorization_factorial_le_div_pred Nat.prime_two h)

/-- The odd part of `h!` divides `∏_{i<h} (l + (c+i) 2^e)`. -/
theorem oddFact_dvd_prod (e l c h : ℕ) :
    oddFact h ∣ ∏ i ∈ range h, (l + (c + i) * 2 ^ e) := by
  refine dvd_prod_arith l c (Nat.div_dvd_of_dvd (Nat.ordProj_dvd _ _)) ?_
  exact ((Nat.coprime_ordCompl Nat.prime_two (Nat.factorial_ne_zero h)).pow_left e)

/-- The cleared value `∏_{i<h} (l + (a+i+1) 2^e) / oddFact h ∈ ℕ`. -/
def binomNum (e l a h : ℕ) : ℕ :=
  (∏ i ∈ range h, (l + (a + 1 + i) * 2 ^ e)) / oddFact h

/-- **Cleared values at `l/k`**: `k^h 2^{v₂(h!)} Δ(l/k + a; h) = binomNum e l a h` with
`k = 2^e`, in any field of characteristic zero. -/
theorem cleared_binomPoly {R : Type*} [Field R] [CharZero R] (e l a h : ℕ) :
    ((2 : R) ^ e) ^ h * twoFact h * (binomPoly R h).eval ((l : R) / 2 ^ e + a) =
      binomNum e l a h := by
  have hk0 : (2 : R) ^ e ≠ 0 := pow_ne_zero _ two_ne_zero
  have hQ0 : (oddFact h : R) ≠ 0 := Nat.cast_ne_zero.mpr (oddFact_pos h).ne'
  have hT0 : (twoFact h : R) ≠ 0 := Nat.cast_ne_zero.mpr (twoFact_pos h).ne'
  have hfac : (h.factorial : R) = twoFact h * oddFact h := by
    rw [← Nat.cast_mul, twoFact_mul_oddFact]
  have hprod : ((∏ i ∈ range h, (l + (a + 1 + i) * 2 ^ e) : ℕ) : R) =
      ((2 : R) ^ e) ^ h * ∏ i ∈ range h, ((l : R) / 2 ^ e + a + ((i : R) + 1)) := by
    push_cast
    calc ∏ i ∈ range h, ((l : R) + (a + 1 + i) * 2 ^ e)
        = ∏ i ∈ range h, ((2 : R) ^ e * ((l : R) / 2 ^ e + a + ((i : R) + 1))) :=
          Finset.prod_congr rfl fun i _ ↦ by field_simp; ring
      _ = _ := by rw [prod_mul_distrib, prod_const, card_range]
  rw [binomNum, Nat.cast_div (oddFact_dvd_prod e l (a + 1) h) hQ0, hprod, binomPoly, eval_mul,
    eval_C, eval_prod, hfac]
  simp only [eval_add, eval_X, eval_C]
  field_simp

/-- **Size of the cleared values**: `binomNum ≤ k^h 2^h 2^{⌈l/k + a⌉ + h + 1}` with `k = 2^e`;
linear in `h` (no `h log h`). -/
theorem binomNum_le (e l a h : ℕ) :
    (binomNum e l a h : ℝ) ≤
      ((2 : ℝ) ^ e) ^ h * 2 ^ h * 2 ^ (⌈(l : ℝ) / 2 ^ e + a⌉₊ + h + 1) := by
  have hC := cleared_binomPoly (R := ℂ) e l a h
  have hz : ‖((l : ℂ) / 2 ^ e + a)‖ = (l : ℝ) / 2 ^ e + a := by
    rw [show ((l : ℂ) / 2 ^ e + a) = (((l : ℝ) / 2 ^ e + a : ℝ) : ℂ) by push_cast; ring]
    exact Complex.norm_of_nonneg (by positivity)
  have hΔ := norm_binomDelta_le h 1 0 ((l : ℂ) / 2 ^ e + a)
  rw [binomDelta, hasseDeriv_zero, LinearMap.id_apply, pow_one, hz, mul_one] at hΔ
  have hn : (binomNum e l a h : ℝ) = ‖((binomNum e l a h : ℕ) : ℂ)‖ := by
    rw [Complex.norm_natCast]
  rw [hn, ← hC, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_two]
  have hT : (twoFact h : ℝ) ≤ 2 ^ h := by exact_mod_cast twoFact_le h
  gcongr

end Matveev
