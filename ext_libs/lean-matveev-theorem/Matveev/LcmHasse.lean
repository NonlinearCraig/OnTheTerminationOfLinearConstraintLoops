module

public import Matveev.GenBinom
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Algebra.Polynomial.Taylor

/-!
# Denominators of the Hasse derivatives of `Δ(z, l, H)`

The algebraic half of [M] Lemma 8.1 (8.2): with `L = lcm(1, …, H)`, the number
`L^m (1/m!)Δ^{(m)}(x, l, H)` is an integer for all `x ∈ ℤ` (`lcm_pow_mul_hasseDeriv`).

Let `S_L` be the subring of the `p ∈ ℚ[X]` with `p(LX) ∈ ℤ[X]`, i.e. `L^m coeff_m(p) ∈ ℤ` for all
`m`. The `m`-th Hasse derivative at `x` is the `m`-th coefficient of `p(X + x)`, so it is enough
that `Δ(X + x, k) ∈ S_L` for `k ≤ H`.
* `x = 0`: `Δ(X, k + 1) = (X/(k + 1)) ∏_{i<k} (1 + X/(i + 1))`, and each factor is in `S_L`.
* `x → x ± 1`: `Δ(X + 1, k + 1) − Δ(X, k + 1) = Δ(X + 1, k)`, by induction on `k`.
-/

@[expose] public section

open Polynomial Finset

namespace Matveev

namespace LcmHasse

/-- The subring of the `p ∈ ℚ[X]` with `p(LX) ∈ ℤ[X]`. -/
noncomputable def S (L : ℚ) : Subring ℚ[X] :=
  (mapRingHom (Int.castRingHom ℚ)).range.comap (compRingHom (C L * X))

lemma mem_S {L : ℚ} {p : ℚ[X]} :
    p ∈ S L ↔ ∃ q : ℤ[X], q.map (Int.castRingHom ℚ) = p.comp (C L * X) := by
  simp [S, Subring.mem_comap, RingHom.mem_range]

/-- `1 + X/i ∈ S_L` and `X/i ∈ S_L` if `i ∣ L`. -/
lemma C_inv_mul_X_mem {L : ℕ} {i : ℕ} (hi : i ≠ 0) (h : i ∣ L) :
    C ((i : ℚ)⁻¹) * X ∈ S (L : ℚ) := by
  obtain ⟨t, rfl⟩ := h
  refine mem_S.mpr ⟨C (t : ℤ) * X, ?_⟩
  have hi' : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hi
  rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, Polynomial.map_mul, map_C, map_X]
  congr 2
  rw [Nat.cast_mul, inv_mul_cancel_left₀ hi', eq_intCast, Int.cast_natCast]

/-- `Δ(X, k + 1) = (X/(k + 1)) ∏_{i<k} (1 + X/(i + 1))`. -/
lemma mBinom_succ (k : ℕ) : mBinom ℚ (k + 1) =
    C (((k + 1 : ℕ) : ℚ)⁻¹) * X * ∏ i ∈ range k, (1 + C (((i + 1 : ℕ) : ℚ)⁻¹) * X) := by
  have hfac : ∀ i : ℕ, (1 + C (((i + 1 : ℕ) : ℚ)⁻¹) * X : ℚ[X]) =
      C (((i + 1 : ℕ) : ℚ)⁻¹) * (X + C (((i + 1 : ℕ) : ℚ))) := fun i ↦ by
    have : ((i + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
    rw [mul_add, ← C_mul, inv_mul_cancel₀ this, C_1, add_comm]
  rw [mBinom, prod_range_succ', prod_congr rfl fun i _ ↦ hfac i, prod_mul_distrib, ← map_prod,
    prod_inv_distrib]
  have h1 : (∏ i ∈ range k, ((i + 1 : ℕ) : ℚ)) = (k.factorial : ℚ) := by
    rw [← Finset.prod_range_add_one_eq_factorial k]
    push_cast
    rfl
  rw [h1, Nat.factorial_succ, Nat.cast_mul, mul_inv, C_mul]
  simp only [Nat.cast_zero, C_0, add_zero]
  ring

lemma mBinom_mem {H k : ℕ} (hk : k ≤ H) : mBinom ℚ k ∈ S (Nat.lcmUpto H : ℚ) := by
  have hdvd : ∀ i, i + 1 ≤ H → i + 1 ∣ Nat.lcmUpto H := fun i hi ↦
    Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨Nat.succ_pos i, hi⟩)
  rcases k with _ | k
  · simp [mBinom]
  · rw [mBinom_succ]
    refine mul_mem (C_inv_mul_X_mem (Nat.succ_ne_zero k) (hdvd k hk))
      (prod_mem fun i hi ↦ add_mem (one_mem _) (C_inv_mul_X_mem (Nat.succ_ne_zero i) (hdvd i ?_)))
    have := mem_range.mp hi
    omega

/-- `Δ(X + w + 1, k + 1) = Δ(X + w, k + 1) + Δ(X + w + 1, k)`. -/
lemma taylor_add_one (k : ℕ) (w : ℚ) : taylor (w + 1) (mBinom ℚ (k + 1)) =
    taylor w (mBinom ℚ (k + 1)) + taylor (w + 1) (mBinom ℚ k) := by
  rw [taylor_mBinom, taylor_mBinom, taylor_mBinom, prod_range_succ, prod_range_succ']
  have hP : ∏ i ∈ range k, (X + C (w + ((i + 1 : ℕ) : ℚ)) : ℚ[X]) =
      ∏ i ∈ range k, (X + C (w + 1 + (i : ℚ))) :=
    prod_congr rfl fun i _ ↦ by push_cast; rw [add_right_comm, add_assoc w]
  have hk : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hf : (C ((k.factorial : ℚ)⁻¹) : ℚ[X]) =
      C (((k + 1).factorial : ℚ)⁻¹) * C ((k + 1 : ℕ) : ℚ) := by
    rw [← C_mul, Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_right_comm, inv_mul_cancel₀ hk,
      one_mul]
  rw [hP, hf]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, map_add, map_one]
  ring

lemma taylor_mBinom_mem {H k : ℕ} (hk : k ≤ H) (x : ℤ) :
    taylor (x : ℚ) (mBinom ℚ k) ∈ S (Nat.lcmUpto H : ℚ) := by
  induction k generalizing x with
  | zero => simp [mBinom]
  | succ k ih =>
    induction x using Int.induction_on with
    | zero => simpa using mBinom_mem hk
    | succ i hi =>
      have h := ih (by omega) ((i : ℤ) + 1)
      push_cast at hi h ⊢
      rw [taylor_add_one]
      exact add_mem hi h
    | pred i hi =>
      have h := ih (by omega) (-(i : ℤ))
      have e := taylor_add_one k (-(i : ℚ) - 1)
      rw [sub_add_cancel] at e
      push_cast at hi h ⊢
      rw [eq_sub_of_add_eq e.symm]
      exact sub_mem hi h

/-- **The algebraic half of [M] (8.2)**: `lcm(1, …, H)^m` clears the `m`-th Hasse derivative of
`Δ(z, l, H)` at every integer. -/
theorem lcm_pow_mul_hasseDeriv {H : ℕ} (hH : 1 ≤ H) (l m : ℕ) (x : ℤ) :
    ∃ k : ℤ, (Nat.lcmUpto H : ℚ) ^ m * (hasseDeriv m (genBinom ℚ H l)).eval (x : ℚ) = k := by
  have h : taylor (x : ℚ) (genBinom ℚ H l) ∈ S (Nat.lcmUpto H : ℚ) := by
    rw [genBinom, taylor_mul, ← taylorAlgHom_apply, map_pow, taylorAlgHom_apply]
    exact mul_mem (pow_mem (taylor_mBinom_mem le_rfl x) _)
      (taylor_mBinom_mem (Nat.mod_lt l hH).le x)
  obtain ⟨q, hq⟩ := mem_S.mp h
  refine ⟨q.coeff m, ?_⟩
  have hc := congrArg (fun p : ℚ[X] ↦ p.coeff m) hq
  simp only [coeff_map, comp_C_mul_X_coeff, taylor_coeff, eq_intCast] at hc
  rw [hc, mul_comm]

end LcmHasse

end Matveev
