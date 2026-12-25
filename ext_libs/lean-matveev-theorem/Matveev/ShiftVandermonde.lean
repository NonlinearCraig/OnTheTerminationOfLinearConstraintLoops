module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Discrete exponential polynomials: vanishing at `0, …, n−1` forces vanishing

Blueprint C10a, replacing Baker's generalized Vandermonde determinant (Ch. 3, Lemma 3).

**Theorem** (`eq_zero_of_sum_eval_mul_pow_eq_zero`). Let `w_s` (`s ∈ S`) be distinct and nonzero
elements of a field of characteristic zero, and `P_s` polynomials of degree `< d`. If
`u(j) = Σ_s P_s(j) w_s^j = 0` for `0 ≤ j < |S| d`, then every `P_s = 0`.

*Proof.* With the Euler operator `θ = X d/dX`, `Σ_j R_j j^m w^j = (θ^m R)(w)`, so for any
polynomial `R` of degree `< |S| d`

`0 = Σ_j R_j u(j) = Σ_s (P_s(θ) R)(w_s)`   (`eval_twist`).

If `P_{s₀} ≠ 0` has degree `e`, take `R = (X − w_{s₀})^e ∏_{s ≠ s₀} (X − w_s)^d`. Since `θ` lowers
the order of vanishing at `w` by one, multiplying the cofactor's value by `e w`
(`euler_iterate_root`), the terms `s ≠ s₀` vanish and the term `s₀` is
`lead(P_{s₀}) e! w_{s₀}^e ∏_{s ≠ s₀} (w_{s₀} − w_s)^d ≠ 0` (`eval_twist_eq`). ∎
-/

@[expose] public section

open Polynomial Finset

namespace Matveev

variable {K : Type*} [Field K]

/-- The Euler operator `θ R = X R'`. -/
noncomputable def euler (R : K[X]) : K[X] := X * derivative R

lemma coeff_euler_iterate (m : ℕ) (R : K[X]) (j : ℕ) :
    (euler^[m] R).coeff j = (j : K) ^ m * R.coeff j := by
  induction m generalizing R with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', euler]
    rcases j with _ | j
    · simp
    · rw [coeff_X_mul, coeff_derivative, ih]
      push_cast
      ring

lemma natDegree_euler_iterate_le (m : ℕ) (R : K[X]) : (euler^[m] R).natDegree ≤ R.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_euler_iterate, coeff_eq_zero_of_natDegree_lt hN, mul_zero]

lemma eval_euler_iterate (m : ℕ) (R : K[X]) (w : K) :
    (euler^[m] R).eval w = ∑ j ∈ range (R.natDegree + 1), R.coeff j * (j : K) ^ m * w ^ j := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_euler_iterate_le m R))]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [coeff_euler_iterate]; ring

/-- `P(θ) R = Σ_m P_m θ^m R`. -/
noncomputable def twist (P R : K[X]) : K[X] :=
  ∑ m ∈ range (P.natDegree + 1), C (P.coeff m) * euler^[m] R

/-- `(P(θ) R)(w) = Σ_j R_j P(j) w^j`. -/
lemma eval_twist (P R : K[X]) (w : K) :
    (twist P R).eval w = ∑ j ∈ range (R.natDegree + 1), R.coeff j * P.eval (j : K) * w ^ j := by
  simp only [twist, eval_finsetSum, eval_mul, eval_C, eval_euler_iterate, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [eval_eq_sum_range, mul_sum, sum_mul]
  exact sum_congr rfl fun m _ ↦ by ring

/-- `θ ((X − w)^{e+1} G) = (X − w)^e · X ((e+1) G + (X − w) G')`. -/
lemma euler_root (e : ℕ) (w : K) (G : K[X]) :
    euler ((X - C w) ^ (e + 1) * G) =
      (X - C w) ^ e * (X * (C ((e : K) + 1) * G + (X - C w) * derivative G)) := by
  unfold euler
  simp only [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero,
    mul_one, Nat.add_sub_cancel]
  rw [pow_succ]
  push_cast
  simp only [C_add, C_1, map_natCast]
  ring

/-- `θ^m ((X − w)^e G) = (X − w)^{e−m} G'` with `G'(w) = e(e−1)⋯(e−m+1) w^m G(w)`. -/
lemma euler_iterate_root (e : ℕ) (w : K) (G : K[X]) :
    ∀ m ≤ e, ∃ G' : K[X], euler^[m] ((X - C w) ^ e * G) = (X - C w) ^ (e - m) * G' ∧
      G'.eval w = (e.descFactorial m : K) * w ^ m * G.eval w := by
  intro m
  induction m with
  | zero => intro _; exact ⟨G, by simp, by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨G', hG', hG'w⟩ := ih (by omega)
    refine ⟨X * (C (((e - m - 1 : ℕ) : K) + 1) * G' + (X - C w) * derivative G'), ?_, ?_⟩
    · rw [Function.iterate_succ_apply', hG', show e - m = (e - m - 1) + 1 by omega, euler_root,
        show e - (m + 1) = e - m - 1 by omega, show e - m - 1 + 1 - 1 = e - m - 1 by omega]
    · rw [eval_mul, eval_X, eval_add, eval_mul, eval_C, hG'w, eval_mul, eval_sub, eval_X, eval_C,
        sub_self, zero_mul, add_zero, Nat.descFactorial_succ]
      have : ((e - m - 1 : ℕ) : K) + 1 = ((e - m : ℕ) : K) := by
        rw [show e - m = (e - m - 1) + 1 by omega]; push_cast; ring
      rw [this]
      push_cast
      ring

/-- **The twisted evaluation at a root of order `e`.** If `deg P ≤ e` then
`(P(θ) ((X − w)^e G))(w) = P_e · e! w^e G(w)`; in particular it is `0` when `deg P < e`. -/
lemma eval_twist_eq (P G : K[X]) (w : K) {e : ℕ} (he : P.natDegree ≤ e) :
    (twist P ((X - C w) ^ e * G)).eval w = P.coeff e * (e.factorial * w ^ e * G.eval w) := by
  have hterm : ∀ m ≤ e, (euler^[m] ((X - C w) ^ e * G)).eval w =
      if m = e then (e.factorial : K) * w ^ e * G.eval w else 0 := by
    intro m hm
    obtain ⟨G', hG', hG'w⟩ := euler_iterate_root e w G m hm
    rw [hG', eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self, hG'w]
    split_ifs with h
    · subst h; simp [Nat.descFactorial_self]
    · rw [zero_pow (by omega), zero_mul]
  unfold twist
  rw [eval_finsetSum]
  rw [sum_eq_single e]
  · simp only [eval_mul, eval_C, hterm e le_rfl, ↓reduceIte]
  · intro b hb hbe
    simp only [eval_mul, eval_C, hterm b ((Nat.lt_succ_iff.mp (mem_range.mp hb)).trans he), hbe,
      ↓reduceIte, mul_zero]
  · intro he'
    have : P.natDegree < e := by
      by_contra h; exact he' (mem_range.mpr (by omega))
    rw [eval_mul, eval_C, coeff_eq_zero_of_natDegree_lt this, zero_mul]

variable [CharZero K]

/-- **Discrete exponential polynomials** (replacing Baker's generalized Vandermonde). If
`w_s` (`s ∈ S`) are distinct and nonzero, `deg P_s < d`, and `Σ_s P_s(j) w_s^j = 0` for all
`j < |S| d`, then every `P_s = 0`. -/
theorem eq_zero_of_sum_eval_mul_pow_eq_zero {ι : Type*} (S : Finset ι)
    (w : ι → K) (hw : Set.InjOn w S) (hw0 : ∀ s ∈ S, w s ≠ 0) (P : ι → K[X]) {d : ℕ}
    (hd : ∀ s ∈ S, (P s).natDegree < d)
    (h0 : ∀ j < S.card * d, ∑ s ∈ S, (P s).eval (j : K) * w s ^ j = 0) :
    ∀ s ∈ S, P s = 0 := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨s₀, hs₀, hP₀⟩ := hne
  set e := (P s₀).natDegree
  set G := ∏ s ∈ S.erase s₀, (X - C (w s)) ^ d with hG
  set R := (X - C (w s₀)) ^ e * G with hR
  -- the degree of `R`
  have hRdeg : R.natDegree < S.card * d := by
    have h1 : ((X - C (w s₀)) ^ e).natDegree ≤ e :=
      natDegree_pow_le.trans (by rw [natDegree_X_sub_C, mul_one])
    have h2 : G.natDegree ≤ (S.erase s₀).card * d := by
      rw [hG]
      calc (∏ s ∈ S.erase s₀, (X - C (w s)) ^ d).natDegree
          ≤ ∑ s ∈ S.erase s₀, ((X - C (w s)) ^ d).natDegree := natDegree_prod_le _ _
        _ ≤ ∑ _s ∈ S.erase s₀, d :=
            Finset.sum_le_sum (f := fun s ↦ ((X - C (w s)) ^ d).natDegree) (g := fun _ ↦ d)
            fun s _ ↦
            natDegree_pow_le.trans (by rw [natDegree_X_sub_C, mul_one])
        _ = (S.erase s₀).card * d := by rw [sum_const, smul_eq_mul]
    have h3 := natDegree_mul_le (p := (X - C (w s₀)) ^ e) (q := G)
    have hcard : (S.erase s₀).card + 1 = S.card := card_erase_add_one hs₀
    have he : e < d := hd s₀ hs₀
    calc R.natDegree ≤ e + (S.erase s₀).card * d := h3.trans (Nat.add_le_add h1 h2)
      _ < d + (S.erase s₀).card * d := by omega
      _ = S.card * d := by rw [← hcard]; ring
  -- `0 = Σ_s (P_s(θ) R)(w_s)`
  have hsum : ∑ s ∈ S, (twist (P s) R).eval (w s) = 0 := by
    simp only [eval_twist]
    rw [sum_comm]
    refine sum_eq_zero fun j hj ↦ ?_
    have hj' : j < S.card * d := lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hj)) hRdeg
    rw [show (∑ s ∈ S, R.coeff j * (P s).eval (j : K) * w s ^ j) =
        R.coeff j * ∑ s ∈ S, (P s).eval (j : K) * w s ^ j by
      rw [mul_sum]; exact sum_congr rfl fun s _ ↦ by ring, h0 j hj', mul_zero]
  -- the terms `s ≠ s₀` vanish
  have hother : ∀ s ∈ S, s ≠ s₀ → (twist (P s) R).eval (w s) = 0 := by
    intro s hs hss₀
    have hRs : R = (X - C (w s)) ^ d *
        ((X - C (w s₀)) ^ e * ∏ s' ∈ (S.erase s₀).erase s, (X - C (w s')) ^ d) := by
      rw [hR, hG, ← mul_prod_erase (S.erase s₀) (fun s' ↦ (X - C (w s')) ^ d)
        (mem_erase.mpr ⟨hss₀, hs⟩)]
      ring
    rw [hRs, eval_twist_eq _ _ _ (hd s hs).le, coeff_eq_zero_of_natDegree_lt (hd s hs), zero_mul]
  -- the term `s₀` does not
  have hmain : (twist (P s₀) R).eval (w s₀) =
      (P s₀).leadingCoeff * (e.factorial * w s₀ ^ e * G.eval (w s₀)) := by
    rw [hR, eval_twist_eq _ _ _ le_rfl]; rfl
  have hGw : G.eval (w s₀) ≠ 0 := by
    rw [hG, eval_prod]
    refine prod_ne_zero_iff.mpr fun s hs ↦ ?_
    rw [eval_pow, eval_sub, eval_X, eval_C]
    refine pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ ?_)
    obtain ⟨hss₀, hs'⟩ := mem_erase.mp hs
    exact hss₀ (hw hs' hs₀ h.symm)
  have hne0 : (twist (P s₀) R).eval (w s₀) ≠ 0 := by
    rw [hmain]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hP₀) (mul_ne_zero (mul_ne_zero
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero e)) (pow_ne_zero _ (hw0 s₀ hs₀))) hGw)
  rw [← add_sum_erase S _ hs₀, sum_eq_zero (fun s hs ↦ hother s (mem_of_mem_erase hs)
    (ne_of_mem_erase hs)), add_zero] at hsum
  exact hne0 hsum

end Matveev
