module

public import Matveev.BinomialPoly

/-!
# Linear independence of shifted powers of Baker's binomial polynomial

Blueprint C10b (Baker, *Transcendental Number Theory*, Ch. 3, Lemma 2).

* `shift_indep` (Baker's Lemma 2): if `deg P = n`, `m ≤ n` and the coefficients of degree
  `n − m, …, n` of `Σ_{j ≤ m} c_j P(X + j)` vanish, then all `c_j = 0`. The coefficient of degree
  `n − s` is `Σ_{i ≤ s} C(n−s+i, i) P_{n−s+i} M_i` with the moments `M_i = Σ_j c_j j^i`, a
  triangular system with diagonal `C(n, s) P_n ≠ 0`; so `M_0 = ⋯ = M_m = 0`, and evaluating the
  Lagrange-type polynomial `∏_{j ≠ j₀}(X − j)` isolates `c_{j₀}`.
* `binomFamily_indep`: the polynomials `Δ(X + a; h)^{b+1}` (`a < h`, `b ≤ L`) are linearly
  independent (downward induction on `b`: the degrees `h(b+1)` are `h` apart).
-/

@[expose] public section

open Polynomial Finset

namespace Matveev

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- `Σ_j c_j Q(j) = Σ_i Q_i M_i` for `deg Q ≤ m`. -/
lemma sum_mul_eval_eq {m : ℕ} (c : ℕ → K) (Q : K[X]) (hQ : Q.natDegree ≤ m) :
    ∑ j ∈ range (m + 1), c j * Q.eval (j : K) =
      ∑ i ∈ range (m + 1), Q.coeff i * ∑ j ∈ range (m + 1), c j * (j : K) ^ i := by
  simp only [eval_eq_sum_range' (Nat.lt_succ_of_le hQ), mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

/-- **Baker's Lemma 2.** If `deg P = n ≥ m` and the coefficients of degrees `n − m, …, n` of
`Σ_{j ≤ m} c_j P(X + j)` vanish, then `c_0 = ⋯ = c_m = 0`. -/
theorem shift_indep {P : K[X]} (hP : P ≠ 0) {m : ℕ} (hm : m ≤ P.natDegree) (c : ℕ → K)
    (htop : ∀ s ≤ m,
      (∑ j ∈ range (m + 1), C (c j) * taylor (j : K) P).coeff (P.natDegree - s) = 0) :
    ∀ j ≤ m, c j = 0 := by
  set n := P.natDegree with hn
  set M : ℕ → K := fun i ↦ ∑ j ∈ range (m + 1), c j * (j : K) ^ i with hM
  -- the coefficient of degree `n − s` in terms of the moments
  have hcoeff : ∀ s ≤ m, (∑ j ∈ range (m + 1), C (c j) * taylor (j : K) P).coeff (n - s) =
      ∑ i ∈ range (s + 1), ((n - s + i).choose (n - s) : K) * P.coeff (n - s + i) * M i := by
    intro s hs
    rw [finsetSum_coeff]
    simp only [coeff_C_mul, taylor_coeff]
    have hdeg : (hasseDeriv (n - s) P).natDegree < s + 1 := by
      rw [natDegree_hasseDeriv]; omega
    simp only [eval_eq_sum_range' hdeg, hasseDeriv_coeff, mul_sum, hM]
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    rw [show i + (n - s) = n - s + i by ring]
    ring
  -- all moments `M_0, …, M_m` vanish
  have hlead : P.coeff n ≠ 0 := by rw [hn, coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hP
  have hMz : ∀ s ≤ m, M s = 0 := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro hs
      have h := htop s hs
      rw [hcoeff s hs, sum_range_succ, sum_eq_zero (fun i hi ↦ by
        rw [ih i (mem_range.mp hi) (by have := mem_range.mp hi; omega), mul_zero]), zero_add,
        show n - s + s = n by omega] at h
      have hc : ((n - s + s).choose (n - s) : K) ≠ 0 := Nat.cast_ne_zero.mpr
        (Nat.choose_pos (by omega)).ne'
      rw [show n - s + s = n by omega] at hc
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hc hlead)
  -- isolate each `c_{j₀}`
  intro j₀ hj₀
  set Q : K[X] := ∏ j ∈ (range (m + 1)).erase j₀, (X - C (j : K)) with hQ
  have hQdeg : Q.natDegree ≤ m := by
    rw [hQ, natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _]
    simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one]
    rw [card_erase_of_mem (mem_range.mpr (by omega)), card_range]; omega
  have h1 := sum_mul_eval_eq c Q hQdeg
  have hR : ∑ i ∈ range (m + 1), Q.coeff i * ∑ j ∈ range (m + 1), c j * (j : K) ^ i = 0 :=
    sum_eq_zero fun i hi ↦ by
      rw [show (∑ j ∈ range (m + 1), c j * (j : K) ^ i) = M i from rfl,
        hMz i (by have := mem_range.mp hi; omega), mul_zero]
  have hL : ∑ j ∈ range (m + 1), c j * Q.eval (j : K) = c j₀ * Q.eval (j₀ : K) :=
    sum_eq_single j₀ (fun j hj hjj₀ ↦ by
      rw [hQ, eval_prod, prod_eq_zero (mem_erase.mpr ⟨hjj₀, hj⟩) (by simp), mul_zero])
      (fun h ↦ absurd (mem_range.mpr (by omega)) h)
  rw [hL, hR] at h1
  have hQj : Q.eval (j₀ : K) ≠ 0 := by
    rw [hQ, eval_prod]
    refine prod_ne_zero_iff.mpr fun j hj ↦ ?_
    rw [eval_sub, eval_X, eval_C, sub_ne_zero, Ne, Nat.cast_inj]
    exact fun h ↦ (mem_erase.mp hj).1 h.symm
  exact (mul_eq_zero.mp h1).resolve_right hQj

lemma natDegree_binomPoly (h : ℕ) : (binomPoly K h).natDegree = h := by
  rw [binomPoly, natDegree_C_mul (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero h))),
    natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_add_C _]
  simp only [natDegree_X_add_C, sum_const, card_range, smul_eq_mul, mul_one]

lemma binomPoly_ne_zero (h : ℕ) : binomPoly K h ≠ 0 := by
  rw [binomPoly]
  exact mul_ne_zero (C_ne_zero.mpr (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero h))))
    (prod_ne_zero_iff.mpr fun i _ ↦ X_add_C_ne_zero _)

/-- **Linear independence of `Δ(X + a; h)^{b+1}`** (`a < h`, `b ≤ L`). -/
theorem binomFamily_indep {h : ℕ} (hh : 1 ≤ h) (L : ℕ) (c : ℕ → ℕ → K)
    (hsum : ∑ b ∈ range (L + 1), ∑ a ∈ range h,
      C (c a b) * taylor (a : K) (binomPoly K h ^ (b + 1)) = 0) :
    ∀ a < h, ∀ b ≤ L, c a b = 0 := by
  induction L with
  | zero =>
    intro a ha b hb
    obtain rfl : b = 0 := by omega
    rw [sum_range_one] at hsum
    have hP : binomPoly K h ^ (0 + 1) ≠ 0 := pow_ne_zero _ (binomPoly_ne_zero h)
    have hdeg : (binomPoly K h ^ (0 + 1)).natDegree = h := by
      rw [natDegree_pow, natDegree_binomPoly]; ring
    have := shift_indep hP (m := h - 1) (by omega) (fun j ↦ c j 0) (fun s _ ↦ by
      rw [show h - 1 + 1 = h by omega, hsum, coeff_zero])
    exact this a (by omega)
  | succ L ih =>
    intro a ha b hb
    rw [sum_range_succ] at hsum
    set S := ∑ b ∈ range (L + 1), ∑ a ∈ range h,
      C (c a b) * taylor (a : K) (binomPoly K h ^ (b + 1))
      with hS
    set T := ∑ a ∈ range h, C (c a (L + 1)) * taylor (a : K) (binomPoly K h ^ (L + 1 + 1))
      with hT
    have hSdeg : S.natDegree ≤ (L + 1) * h := by
      refine natDegree_sum_le_of_forall_le _ _ fun b hb ↦ ?_
      refine natDegree_sum_le_of_forall_le _ _ fun a _ ↦ ?_
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [natDegree_taylor, natDegree_pow, natDegree_binomPoly]
      exact Nat.mul_le_mul_right _ (by have := mem_range.mp hb; omega)
    have hP : binomPoly K h ^ (L + 1 + 1) ≠ 0 := pow_ne_zero _ (binomPoly_ne_zero h)
    have hdeg : (binomPoly K h ^ (L + 1 + 1)).natDegree = (L + 2) * h := by
      rw [natDegree_pow, natDegree_binomPoly]
    have hT0 : ∀ a < h, c a (L + 1) = 0 := by
      have := shift_indep hP (m := h - 1)
        (by rw [hdeg]; exact (Nat.sub_le h 1).trans (Nat.le_mul_of_pos_left h (by omega)))
        (fun j ↦ c j (L + 1))
        (fun s hs ↦ by
          rw [show h - 1 + 1 = h by omega]
          change T.coeff _ = 0
          have hTS : T = -S := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hsum
          rw [hTS, coeff_neg, coeff_eq_zero_of_natDegree_lt, neg_zero]
          rw [hdeg]
          have : (L + 1) * h + h = (L + 2) * h := by ring
          omega)
      exact fun a ha ↦ this a (by omega)
    have hT00 : T = 0 := by
      rw [hT]
      exact sum_eq_zero fun a ha ↦ by rw [hT0 a (mem_range.mp ha), C_0, zero_mul]
    rw [hT00, add_zero] at hsum
    rcases Nat.lt_or_ge b (L + 1) with hbL | hbL
    · exact ih hsum a ha b (by omega)
    · obtain rfl : b = L + 1 := by omega
      exact hT0 a ha

end Matveev
