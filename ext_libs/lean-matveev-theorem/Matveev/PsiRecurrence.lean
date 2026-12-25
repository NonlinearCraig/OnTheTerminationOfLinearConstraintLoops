module

public import Matveev.RS12Weights
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Analysis.SpecialFunctions.Log.Sum
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Floor.Semifield
set_option linter.unusedVariables false

/-!
# `ψ(n) ≤ 1.03883 n` for all `n`, from the range `n ≤ 500000`

Chebyshev's method with the weights of `Matveev/RS12Weights.lean`. The strategy is that of
`RosserSchoenfeld1962.v1` in teorth/IEANTN (see `docs/blueprint/rosser-schoenfeld.md`); the proofs
here were written independently.

Let `T(N) = log N! = Σ_{m ≤ N} Λ(m)⌊N/m⌋`.
* `sum_weights_T`: `Σ w(d) T(⌊N/d⌋) = Σ_m Λ(m) E(⌊N/m⌋)`, and `E ≥ 0`, `E ≥ 1` on `[1, 60)`. So
  `ψ(N) − ψ(N/60) ≤ Σ w(d) T(⌊N/d⌋)` (`psi_sub_le`).
* `T(⌊y⌋) = y log y − y + O(log y + 1)` (Mathlib), and `Σ w(d)/d = 0`. So the sum is at most
  `A N + (Σ|w|)(log N + 1)`, `A = −Σ w(d) log d/d ≤ 1.0156` (`slope_le`).
* `psi_le_of_finite`: strong induction.
-/

@[expose] public section

open Finset Real
open ArithmeticFunction hiding log

namespace Matveev

namespace RS12

open PackedCheck

/-- `T(N) = Σ_{n ≤ N} log n`. -/
noncomputable def T (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, log n

lemma T_eq (N : ℕ) : T N = ∑ m ∈ Ioc 0 N, Λ m * ((N / m : ℕ) : ℝ) := by
  rw [T, ← sum_Ioc_mul_zeta_eq_sum, vonMangoldt_mul_zeta]
  rfl

lemma T_div {N d : ℕ} (hd : 0 < d) :
    T (N / d) = ∑ m ∈ Ioc 0 N, Λ m * ((N / m / d : ℕ) : ℝ) := by
  rw [T_eq]
  have e : ∀ m, N / d / m = N / m / d := fun m ↦ Nat.div_right_comm N d m
  simp only [e]
  refine sum_subset (Ioc_subset_Ioc_right (Nat.div_le_self N d)) fun m hm hm' ↦ ?_
  have hlt : N / d < m := by
    by_contra h
    exact hm' (mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1, not_lt.mp h⟩)
  rw [← e, Nat.div_eq_of_lt hlt, Nat.cast_zero, mul_zero]

lemma sum_T (l : List (ℕ × ℤ)) (hl : ∀ t ∈ l, 0 < t.1) (N : ℕ) :
    (l.map fun t ↦ (t.2 : ℝ) * T (N / t.1)).sum =
      ∑ m ∈ Ioc 0 N, Λ m * ((E l (N / m) : ℤ) : ℝ) := by
  induction l with
  | nil => simp [E]
  | cons t l ih =>
    rw [List.map_cons, List.sum_cons, ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs),
      T_div (hl t List.mem_cons_self), mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun m _ ↦ ?_
    simp only [E, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    ring

lemma psi_nat (N : ℕ) : Chebyshev.psi N = ∑ m ∈ Ioc 0 N, Λ m := by
  rw [Chebyshev.psi, Nat.floor_natCast]

lemma weights_spec : (∀ t ∈ weights neg pos, 0 < t.1 ∧ t.1 ∣ 360360) ∧
    ((weights neg pos).map fun t ↦ t.2 * ((360360 / t.1 : ℕ) : ℤ)).sum = 0 :=
  have h := checkAt_sound (check_eq 29 360360 60 1000000 neg pos ▸ check_weights)
  ⟨h.1, h.2.1⟩

/-- `ψ(N) − ψ(N/60) ≤ Σ w(d) T(⌊N/d⌋)`. -/
theorem psi_sub_le (N : ℕ) : 1000000 * (Chebyshev.psi N - Chebyshev.psi (N / 60 : ℕ)) ≤
    ((weights neg pos).map fun t ↦ (t.2 : ℝ) * T (N / t.1)).sum := by
  rw [sum_T _ fun t ht ↦ (weights_spec.1 t ht).1, psi_nat, psi_nat,
    ← sum_Ioc_consecutive _ (Nat.zero_le (N / 60)) (Nat.div_le_self N 60), add_sub_cancel_left,
    ← sum_Ioc_consecutive _ (Nat.zero_le (N / 60)) (Nat.div_le_self N 60), mul_sum]
  have h1 : 0 ≤ ∑ m ∈ Ioc 0 (N / 60), Λ m * ((E (weights neg pos) (N / m) : ℤ) : ℝ) :=
    sum_nonneg fun m _ ↦ mul_nonneg vonMangoldt_nonneg (Int.cast_nonneg (E_nonneg _))
  have h2 : ∑ m ∈ Ioc (N / 60) N, 1000000 * Λ m ≤
      ∑ m ∈ Ioc (N / 60) N, Λ m * ((E (weights neg pos) (N / m) : ℤ) : ℝ) := by
    refine sum_le_sum fun m hm ↦ ?_
    obtain ⟨hm1, hm2⟩ := mem_Ioc.mp hm
    have hm0 : 0 < m := by omega
    have hlo : 1 ≤ N / m := (Nat.one_le_div_iff hm0).mpr hm2
    have hhi : N / m < 60 := by
      rw [Nat.div_lt_iff_lt_mul hm0, mul_comm]
      exact (Nat.div_lt_iff_lt_mul (by norm_num)).mp hm1
    have hE : (1000000 : ℝ) ≤ ((E (weights neg pos) (N / m) : ℤ) : ℝ) := by
      exact_mod_cast le_E hlo hhi
    rw [mul_comm (1000000 : ℝ)]
    exact mul_le_mul_of_nonneg_left hE vonMangoldt_nonneg
  linarith

/-- `|T(⌊N/d⌋) − (y log y − y)| ≤ log N + 1`, `y = N/d ≥ 1`. -/
lemma abs_T_sub_le {N d : ℕ} (hd : 0 < d) (hdN : d ≤ N) :
    |T (N / d) - ((N / d : ℝ) * log (N / d) - N / d)| ≤ log N + 1 := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hN : (0 : ℝ) < N := hd'.trans_le (Nat.cast_le.mpr hdN)
  have hy : (1 : ℝ) ≤ N / d := (one_le_div hd').mpr (Nat.cast_le.mpr hdN)
  have hT : T (N / d) = ∑ n ∈ Ioc 0 ⌊(N / d : ℝ)⌋₊, log n := by
    rw [T, Nat.floor_div_eq_div]
  have hle : log (N / d : ℝ) ≤ log N :=
    log_le_log (by positivity) (div_le_self hN.le (by exact_mod_cast hd))
  have h1 := sum_log_le hy
  have h2 := le_sum_log hy
  rw [hT, abs_le]
  constructor <;> linarith

/-- The main term of the weighted sum. -/
lemma sum_main (l : List (ℕ × ℤ)) (hl : ∀ t ∈ l, 0 < t.1) {N : ℕ} (hN : 0 < N) :
    (l.map fun t ↦ (t.2 : ℝ) * ((N / t.1 : ℝ) * log (N / t.1) - N / t.1)).sum =
      (N * log N - N) * (l.map fun t ↦ (t.2 : ℝ) / t.1).sum -
        N * (l.map fun t ↦ (t.2 : ℝ) * log t.1 / t.1).sum := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  induction l with
  | nil => simp
  | cons t l ih =>
    have hd : (t.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hl t List.mem_cons_self).ne'
    simp only [List.map_cons, List.sum_cons]
    rw [ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs), log_div hN' hd]
    field_simp
    ring

lemma sum_T_le (l : List (ℕ × ℤ)) {N : ℕ} (hl : ∀ t ∈ l, 0 < t.1 ∧ t.1 ≤ N) :
    (l.map fun t ↦ (t.2 : ℝ) * T (N / t.1)).sum ≤
      (l.map fun t ↦ (t.2 : ℝ) * ((N / t.1 : ℝ) * log (N / t.1) - N / t.1)).sum +
        ((l.map fun t ↦ |t.2|).sum : ℤ) * (log N + 1) := by
  induction l with
  | nil => simp
  | cons t l ih =>
    obtain ⟨hd, hdN⟩ := hl t List.mem_cons_self
    have h1 := ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
    have h2 := abs_T_sub_le hd hdN
    have h3 : (t.2 : ℝ) * (T (N / t.1) - ((N / t.1 : ℝ) * log (N / t.1) - N / t.1)) ≤
        |(t.2 : ℝ)| * (log N + 1) :=
      (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_abs]
    rw [add_mul]
    linarith

/-- The exponent of `p` in `d` (for `d < p^16`). -/
def ex (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, d => if d % p = 0 then ex p k (d / p) + 1 else 0

/-- `d = 2^a 3^b 5^c 7^e 11^f 13^g`. -/
def smooth (d : ℕ) : ℕ :=
  2 ^ ex 2 16 d * 3 ^ ex 3 16 d * 5 ^ ex 5 16 d * 7 ^ ex 7 16 d * 11 ^ ex 11 16 d * 13 ^ ex 13 16 d

lemma weights_smooth : ∀ t ∈ weights neg pos, smooth t.1 = t.1 := by decide +kernel

lemma log_smooth (d : ℕ) : log (smooth d) = ex 2 16 d * log 2 + ex 3 16 d * log 3 +
    ex 5 16 d * log 5 + ex 7 16 d * log 7 + ex 11 16 d * log 11 + ex 13 16 d * log 13 := by
  unfold smooth
  push_cast
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  simp only [log_pow]

/-- `−Σ w(d) (M/d) e_p(d)`. -/
def coef (p : ℕ) (l : List (ℕ × ℤ)) : ℤ :=
  (l.map fun t ↦ t.2 * ((360360 / t.1 : ℕ) : ℤ) * (ex p 16 t.1 : ℤ)).sum

lemma coefs : coef 2 (weights neg pos) = -139608067328 ∧ coef 3 (weights neg pos) = -84098083725 ∧
    coef 5 (weights neg pos) = -39896746735 ∧ coef 7 (weights neg pos) = -23873004470 ∧
    coef 11 (weights neg pos) = -20353713963 ∧ coef 13 (weights neg pos) = -6744808005 := by
  decide +kernel

lemma abs_sum : ((weights neg pos).map fun t ↦ |t.2|).sum ≤ 169200000 := by decide +kernel

lemma sum_log_eq (l : List (ℕ × ℤ)) (hl : ∀ t ∈ l, 0 < t.1 ∧ t.1 ∣ 360360)
    (hs : ∀ t ∈ l, smooth t.1 = t.1) :
    360360 * (l.map fun t ↦ (t.2 : ℝ) * log t.1 / t.1).sum =
      coef 2 l * log 2 + coef 3 l * log 3 + coef 5 l * log 5 + coef 7 l * log 7 +
        coef 11 l * log 11 + coef 13 l * log 13 := by
  induction l with
  | nil => simp [coef]
  | cons t l ih =>
    have h1 := ih (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs))
      fun s h ↦ hs s (List.mem_cons_of_mem _ h)
    obtain ⟨hd, hdvd⟩ := hl t List.mem_cons_self
    have hd' : (t.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hq : ((360360 / t.1 : ℕ) : ℝ) = 360360 / t.1 := by
      rw [Nat.cast_div hdvd hd']; norm_num
    have hlog := log_smooth t.1
    rw [hs t List.mem_cons_self] at hlog
    simp only [coef, List.map_cons, List.sum_cons] at h1 ⊢
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    rw [mul_add, h1, hq, hlog]
    ring

lemma sum_inv_eq (l : List (ℕ × ℤ)) (hl : ∀ t ∈ l, 0 < t.1 ∧ t.1 ∣ 360360) :
    360360 * (l.map fun t ↦ (t.2 : ℝ) / t.1).sum =
      (((l.map fun t ↦ t.2 * ((360360 / t.1 : ℕ) : ℤ)).sum : ℤ) : ℝ) := by
  induction l with
  | nil => simp
  | cons t l ih =>
    have h1 := ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
    obtain ⟨hd, hdvd⟩ := hl t List.mem_cons_self
    have hd' : (t.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hq : ((360360 / t.1 : ℕ) : ℝ) = 360360 / t.1 := by
      rw [Nat.cast_div hdvd hd']; norm_num
    simp only [List.map_cons, List.sum_cons]
    rw [mul_add, h1, Int.cast_add, Int.cast_mul, Int.cast_natCast, hq]
    ring

/-- `p^k ≤ 2^m` gives `log p ≤ (m/k) log 2`. -/
lemma log_le_of_pow_le {p k m : ℕ} (hp : 0 < p) (h : p ^ k ≤ 2 ^ m) :
    (k : ℝ) * log p ≤ m * log 2 := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  rw [← log_pow, ← log_pow]
  exact log_le_log (pow_pos hp' k) (by exact_mod_cast h)

/-- The slope: `−Σ w(d) log d/d ≤ 1.0156`. -/
lemma slope_le : -((weights neg pos).map fun t ↦ (t.2 : ℝ) * log t.1 / t.1).sum ≤ 1015600 := by
  have h := sum_log_eq _ weights_spec.1 weights_smooth
  obtain ⟨c2, c3, c5, c7, c11, c13⟩ := coefs
  rw [c2, c3, c5, c7, c11, c13] at h
  push_cast at h
  have l2 := log_two_lt_d9
  have l3 := log_three_lt_d9
  have l5 := log_five_lt_d9
  have l7 : (26 : ℝ) * log 7 ≤ 73 * log 2 := by
    exact_mod_cast log_le_of_pow_le (p := 7) (k := 26) (m := 73) (by norm_num) (by norm_num)
  have l11 : (37 : ℝ) * log 11 ≤ 128 * log 2 := by
    exact_mod_cast log_le_of_pow_le (p := 11) (k := 37) (m := 128) (by norm_num) (by norm_num)
  have l13 : (57 : ℝ) * log 13 ≤ 211 * log 2 := by
    exact_mod_cast log_le_of_pow_le (p := 13) (k := 57) (m := 211) (by norm_num) (by norm_num)
  linarith

/-- **The recurrence**: `ψ(N) ≤ ψ(N/60) + 1.0156 N + 169.2 (log N + 1)` for `N ≥ 360360`. -/
theorem psi_recurrence {N : ℕ} (hN : 360360 ≤ N) :
    Chebyshev.psi N ≤ Chebyshev.psi (N / 60 : ℕ) + 1.0156 * N + 169.2 * (log N + 1) := by
  have hN0 : 0 < N := by omega
  have h1 := psi_sub_le N
  have h2 := sum_T_le (weights neg pos) (N := N) fun t ht ↦
    ⟨(weights_spec.1 t ht).1,
      (Nat.le_of_dvd (by norm_num) (weights_spec.1 t ht).2).trans hN⟩
  have h3 := sum_main (weights neg pos) (fun t ht ↦ (weights_spec.1 t ht).1) hN0
  have h4 := sum_inv_eq (weights neg pos) weights_spec.1
  rw [weights_spec.2, Int.cast_zero] at h4
  have h5 : ((weights neg pos).map fun t ↦ (t.2 : ℝ) / t.1).sum = 0 :=
    (mul_eq_zero.mp h4).resolve_left (by norm_num)
  rw [h5, mul_zero, zero_sub] at h3
  have h6 : (N : ℝ) * -((weights neg pos).map fun t ↦ (t.2 : ℝ) * log t.1 / t.1).sum ≤
      N * 1015600 := mul_le_mul_of_nonneg_left slope_le (Nat.cast_nonneg N)
  have hlog : 0 ≤ log N + 1 := by
    have : 0 ≤ log N := log_natCast_nonneg N
    linarith
  have h7 : ((((weights neg pos).map fun t ↦ |t.2|).sum : ℤ) : ℝ) * (log N + 1) ≤
      169200000 * (log N + 1) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast abs_sum) hlog
  rw [h3] at h2
  linarith

/-- **Induction**: the bound for `n ≤ 500000` gives the bound for all `n`. -/
theorem psi_le_of_finite (hfin : ∀ n ≤ 500000, Chebyshev.psi (n : ℕ) ≤ 1.03883 * n) (n : ℕ) :
    Chebyshev.psi n ≤ 1.03883 * n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases le_or_gt n 500000 with hn | hn
    · exact hfin n hn
    · have h1 := psi_recurrence (show 360360 ≤ n by omega)
      have h2 := ih (n / 60) (by omega)
      have h3 : ((n / 60 : ℕ) : ℝ) ≤ n / 60 := by
        have := Nat.cast_div_le (α := ℝ) (m := n) (n := 60)
        simpa using this
      have hn' : (500000 : ℝ) < n := by exact_mod_cast hn
      -- `log n ≤ log 500000 + n/500000 − 1`
      have h4 : log n ≤ log 500000 + (n / 500000 - 1) := by
        have hpos : (0 : ℝ) < n / 500000 := by positivity
        have e : log (n / 500000 : ℝ) = log n - log 500000 :=
          log_div (by positivity) (by norm_num)
        have := log_le_sub_one_of_pos hpos
        linarith
      have h5 : log (500000 : ℝ) = 5 * log 2 + 6 * log 5 := by
        rw [show (500000 : ℝ) = 2 ^ 5 * 5 ^ 6 by norm_num, log_mul (by norm_num) (by norm_num),
          log_pow, log_pow]
        norm_num
      have l2 := log_two_lt_d9
      have l5 := log_five_lt_d9
      linarith

end RS12

end Matveev
