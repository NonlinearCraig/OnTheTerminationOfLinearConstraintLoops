module

public import Matveev.BinomialPoly
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Generalized binomial polynomials ([M] §8)

Blueprint M6c2a. Matveev's binomial polynomial is `Δ(z, k) = z(z + 1) ⋯ (z + k − 1)/k!`
(`mBinom`; this is Baker's `binomPoly` shifted by one). For `H ∈ ℕ` the *generalized binomial
polynomial* is

`Δ(z, l, H) = Δ(z, H)^λ Δ(z, h)`, `l = λH + h`, `0 ≤ h < H`        (`genBinom`),

of degree `l`. ([M] allows `h = H` as well; both representations give the same polynomial.)

* **Lemma 8.2** (`sum_genBinom_hasse_le`): for `c, z ∈ ℂ` and every `L`,
  `Σ_{l ≤ L} Σ_{k ≤ l} (1 + |c|)^k |Δ^{[k]}(cz, l, H)| / (e(1 + |c|(|z| + 1)/H))^l
    ≤ (e/(e − 1)) e^{H/e}`,
  where `Δ^{[k]}` is the `k`-th Hasse derivative (`(1/k!) d^k/dz^k`). [M] writes this with the
  pairs `(m, τ)`, `m + τ = k`: since `binom(m + τ, m)|c|^τ ≤ (1 + |c|)^{m+τ}`, the quantities
  `δ(l, m, τ)` of (8.3) are bounded by our summands. The proof is [M]'s:
  `Δ(cz + Y, l, H)` is `1/(H!^λ h!)` times a product of `l` factors `Y + (cz + i)`, `i < H`.
  Then `Σ_k |coeff_k| t^k ≤ ∏ (t + |cz + i|)` (`sum_norm_coeff_prod_mul_pow_le`), and
  `(H/e)^H/H! ≤ 1/e` (`pow_self_le_exp_mul_factorial`).
-/

@[expose] public section

open Polynomial Finset Real

namespace Matveev

variable (R : Type*) [Field R]

/-- Matveev's binomial polynomial `Δ(X, k) = X(X + 1) ⋯ (X + k − 1)/k!` ([M] §8). -/
noncomputable def mBinom (k : ℕ) : R[X] :=
  C ((k.factorial : R)⁻¹) * ∏ i ∈ range k, (X + C (i : R))

/-- Matveev's generalized binomial polynomial `Δ(X, l, H) = Δ(X, H)^λ Δ(X, h)`, `l = λH + h`,
`0 ≤ h < H` ([M] §8). -/
noncomputable def genBinom (H l : ℕ) : R[X] :=
  mBinom R H ^ (l / H) * mBinom R (l % H)

variable {R}

/-- `Δ(X + w, k) = (1/k!) ∏_{i < k} (X + (w + i))`. -/
lemma taylor_mBinom (k : ℕ) (w : R) :
    taylor w (mBinom R k) = C ((k.factorial : R)⁻¹) * ∏ i ∈ range k, (X + C (w + i)) := by
  rw [mBinom, taylor_mul, taylor_C]
  congr 1
  rw [← taylorAlgHom_apply, map_prod]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [taylorAlgHom_apply, taylor_apply, add_comp, X_comp, C_comp, add_assoc, ← C_add]

/-- A weighted bound for the coefficients of `∏ (X − a)`:
`Σ_{n < N} |coeff_n| t^n ≤ ∏ (t + |a|)` for `t ≥ 0`. -/
theorem sum_norm_coeff_prod_mul_pow_le (s : Multiset ℂ) {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    ∑ n ∈ range N, ‖((s.map fun a ↦ X - C a).prod).coeff n‖ * t ^ n ≤
      (s.map fun a ↦ t + ‖a‖).prod := by
  induction s using Multiset.induction_on generalizing N with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    rcases N with _ | N
    · simp
    · rw [sum_range_succ']
      simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    generalize (s.map fun a ↦ X - C a).prod = p at ih ⊢
    have hP0 : 0 ≤ (s.map fun a ↦ t + ‖a‖).prod :=
      Multiset.prod_nonneg (Multiset.forall_mem_map_iff.mpr fun b _ ↦ by positivity)
    -- the `X p` part
    have hX : ∑ n ∈ range N, ‖((X : ℂ[X]) * p).coeff n‖ * t ^ n ≤
        t * ∑ n ∈ range N, ‖p.coeff n‖ * t ^ n := by
      rcases N with _ | N
      · simp
      · rw [sum_range_succ', coeff_X_mul_zero, norm_zero, zero_mul, add_zero, mul_sum,
          sum_range_succ]
        have h3 : ∀ n ∈ range N, ‖((X : ℂ[X]) * p).coeff (n + 1)‖ * t ^ (n + 1) =
            t * (‖p.coeff n‖ * t ^ n) := fun n _ ↦ by rw [coeff_X_mul, pow_succ]; ring
        rw [sum_congr rfl h3]
        have : 0 ≤ t * (‖p.coeff N‖ * t ^ N) := by positivity
        linarith
    have h1 : ∀ n, ‖(((X : ℂ[X]) - C a) * p).coeff n‖ * t ^ n ≤
        ‖((X : ℂ[X]) * p).coeff n‖ * t ^ n + ‖a‖ * (‖p.coeff n‖ * t ^ n) := by
      intro n
      rw [sub_mul, coeff_sub, coeff_C_mul]
      have h2 := norm_sub_le (((X : ℂ[X]) * p).coeff n) (a * p.coeff n)
      rw [norm_mul] at h2
      have ht' : 0 ≤ t ^ n := by positivity
      have h4 := mul_le_mul_of_nonneg_right h2 ht'
      linarith
    have hsum := sum_le_sum fun n (_ : n ∈ range N) ↦ h1 n
    rw [sum_add_distrib, ← mul_sum] at hsum
    have h5 := hX.trans (mul_le_mul_of_nonneg_left (ih N) ht)
    have h6 := mul_le_mul_of_nonneg_left (ih N) (norm_nonneg a)
    linarith

/-- `H^H ≤ e^{H−1} H!` for `H ≥ 1`, that is, `(H/e)^H/H! ≤ 1/e`. -/
lemma pow_self_le_exp_mul_factorial (H : ℕ) (hH : 1 ≤ H) :
    (H : ℝ) ^ H ≤ exp ((H : ℝ) - 1) * H.factorial := by
  induction H, hH using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have h1 : (((k : ℝ) + 1) / k) ^ k ≤ exp 1 := by
      have := add_one_le_exp (1 / (k : ℝ))
      calc (((k : ℝ) + 1) / k) ^ k = (1 / (k : ℝ) + 1) ^ k := by
            congr 1; field_simp; ring
        _ ≤ exp (1 / (k : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) this k
        _ = exp 1 := by rw [← exp_natCast_mul]; congr 1; field_simp
    have h2 : ((k : ℝ) + 1) ^ k = (((k : ℝ) + 1) / k) ^ k * (k : ℝ) ^ k := by
      rw [div_pow]; field_simp
    push_cast
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    calc ((k : ℝ) + 1) ^ k * ((k : ℝ) + 1)
        = (((k : ℝ) + 1) / k) ^ k * (k : ℝ) ^ k * ((k : ℝ) + 1) := by rw [h2]
      _ ≤ exp 1 * (exp ((k : ℝ) - 1) * k.factorial) * ((k : ℝ) + 1) := by
          gcongr
      _ = exp ((k : ℝ) + 1 - 1) * (((k : ℝ) + 1) * k.factorial) := by
          rw [show (k : ℝ) + 1 - 1 = 1 + ((k : ℝ) - 1) by ring, exp_add]; ring

/-- The `l` roots `−(w + i)` of `Δ(X + w, l, H)`: `λ` copies of `i < H` and once `i < h`. -/
def gbRoots (H l : ℕ) (w : ℂ) : Multiset ℂ :=
  (l / H) • (range H).val.map (fun i : ℕ ↦ -(w + i)) +
    (range (l % H)).val.map (fun i : ℕ ↦ -(w + i))

lemma card_gbRoots (H l : ℕ) (w : ℂ) : Multiset.card (gbRoots H l w) = l := by
  simp only [gbRoots, Multiset.card_add, Multiset.card_nsmul, Multiset.card_map, card_val,
    card_range]
  rw [mul_comm]; exact Nat.div_add_mod l H

lemma prod_X_add_C_eq (k : ℕ) (w : ℂ) :
    ∏ i ∈ range k, (X + C (w + i)) =
      (((range k).val.map (fun i : ℕ ↦ -(w + i))).map fun a ↦ X - C a).prod := by
  rw [Multiset.map_map, ← prod_eq_multiset_prod]
  refine prod_congr rfl fun i _ ↦ ?_
  simp [sub_eq_add_neg]

/-- `Δ(X + w, l, H) = (1/(H!^λ h!)) ∏ (X − a)` over `gbRoots`. -/
lemma taylor_genBinom (H l : ℕ) (w : ℂ) :
    taylor w (genBinom ℂ H l) =
      C (((H.factorial : ℂ))⁻¹ ^ (l / H) * ((l % H).factorial : ℂ)⁻¹) *
        ((gbRoots H l w).map fun a ↦ X - C a).prod := by
  rw [genBinom, taylor_mul, taylor_pow, taylor_mBinom, taylor_mBinom, gbRoots, Multiset.map_add,
    Multiset.prod_add, Multiset.map_nsmul, Multiset.prod_nsmul, ← prod_X_add_C_eq,
    ← prod_X_add_C_eq, mul_pow, C_mul, C_pow]
  ring

lemma multiset_prod_map_le_pow {s : Multiset ℂ} {f : ℂ → ℝ} {K : ℝ}
    (h0 : ∀ a ∈ s, 0 ≤ f a) (hK : ∀ a ∈ s, f a ≤ K) :
    (s.map f).prod ≤ K ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ]
    have h1 := ih (fun b hb ↦ h0 b (Multiset.mem_cons_of_mem hb))
      (fun b hb ↦ hK b (Multiset.mem_cons_of_mem hb))
    have h2 : 0 ≤ (s.map f).prod :=
      Multiset.prod_nonneg (Multiset.forall_mem_map_iff.mpr fun b hb ↦
        h0 b (Multiset.mem_cons_of_mem hb))
    calc f a * (s.map f).prod ≤ K * K ^ Multiset.card s :=
          mul_le_mul (hK a (Multiset.mem_cons_self a s)) h1 h2
            ((h0 a (Multiset.mem_cons_self a s)).trans (hK a (Multiset.mem_cons_self a s)))
      _ = K ^ Multiset.card s * K := by ring

/-- **[M] Lemma 8.2, for one `l`**:
`Σ_{k ≤ l} (1 + |c|)^k |Δ^{[k]}(cz, l, H)| ≤ (H + |c|(|z| + 1))^l / (H!^λ h!)`. -/
theorem sum_hasse_genBinom_le (H l : ℕ) (hH : 1 ≤ H) (c z : ℂ) :
    ∑ k ∈ range (l + 1), (1 + ‖c‖) ^ k * ‖(hasseDeriv k (genBinom ℂ H l)).eval (c * z)‖ ≤
      ((H : ℝ) + ‖c‖ * (‖z‖ + 1)) ^ l / ((H.factorial : ℝ) ^ (l / H) * (l % H).factorial) := by
  have hcoef : ∀ k, (hasseDeriv k (genBinom ℂ H l)).eval (c * z) =
      ((H.factorial : ℂ))⁻¹ ^ (l / H) * ((l % H).factorial : ℂ)⁻¹ *
        (((gbRoots H l (c * z)).map fun a ↦ X - C a).prod).coeff k := by
    intro k
    rw [← taylor_coeff, taylor_genBinom, coeff_C_mul]
  have hκ : ‖((H.factorial : ℂ))⁻¹ ^ (l / H) * ((l % H).factorial : ℂ)⁻¹‖ =
      1 / ((H.factorial : ℝ) ^ (l / H) * (l % H).factorial) := by
    rw [norm_mul, norm_pow, norm_inv, norm_inv, Complex.norm_natCast, Complex.norm_natCast,
      one_div, mul_inv, inv_pow]
  have ht : (0 : ℝ) ≤ 1 + ‖c‖ := by positivity
  have hsum := sum_norm_coeff_prod_mul_pow_le (gbRoots H l (c * z)) ht (l + 1)
  have hprod : ((gbRoots H l (c * z)).map fun a ↦ (1 + ‖c‖) + ‖a‖).prod ≤
      ((H : ℝ) + ‖c‖ * (‖z‖ + 1)) ^ l := by
    refine (multiset_prod_map_le_pow (K := (H : ℝ) + ‖c‖ * (‖z‖ + 1))
      (fun a _ ↦ add_nonneg ht (norm_nonneg a)) fun a ha ↦ ?_).trans
      (le_of_eq (by rw [card_gbRoots]))
    -- every root is `−(cz + i)` with `i < H`
    have hi : ∃ i : ℕ, i < H ∧ a = -(c * z + i) := by
      simp only [gbRoots, Multiset.mem_add, Multiset.mem_map, mem_val, mem_range] at ha
      rcases ha with ha | ⟨i, hi, rfl⟩
      · have := Multiset.mem_of_mem_nsmul ha
        simp only [Multiset.mem_map, mem_val, mem_range] at this
        obtain ⟨i, hi, rfl⟩ := this
        exact ⟨i, hi, rfl⟩
      · exact ⟨i, (Nat.mod_lt l (by omega)).trans_le' hi.le, rfl⟩
    obtain ⟨i, hi, rfl⟩ := hi
    have hiR : (i : ℝ) + 1 ≤ H := by exact_mod_cast hi
    have h1 : ‖-(c * z + (i : ℂ))‖ ≤ ‖c‖ * ‖z‖ + i := by
      rw [norm_neg]
      calc ‖c * z + (i : ℂ)‖ ≤ ‖c * z‖ + ‖(i : ℂ)‖ := norm_add_le _ _
        _ = ‖c‖ * ‖z‖ + i := by rw [norm_mul, Complex.norm_natCast]
    nlinarith
  have hP : 0 ≤ ((gbRoots H l (c * z)).map fun a ↦ (1 + ‖c‖) + ‖a‖).prod :=
    Multiset.prod_nonneg (Multiset.forall_mem_map_iff.mpr fun b _ ↦ by positivity)
  have hfac : (0 : ℝ) < (H.factorial : ℝ) ^ (l / H) * (l % H).factorial := by positivity
  calc ∑ k ∈ range (l + 1), (1 + ‖c‖) ^ k * ‖(hasseDeriv k (genBinom ℂ H l)).eval (c * z)‖
      = (1 / ((H.factorial : ℝ) ^ (l / H) * (l % H).factorial)) *
          ∑ k ∈ range (l + 1),
            ‖(((gbRoots H l (c * z)).map fun a ↦ X - C a).prod).coeff k‖ * (1 + ‖c‖) ^ k := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [hcoef, norm_mul, hκ]; ring
    _ ≤ (1 / ((H.factorial : ℝ) ^ (l / H) * (l % H).factorial)) *
          ((H : ℝ) + ‖c‖ * (‖z‖ + 1)) ^ l :=
        mul_le_mul_of_nonneg_left (hsum.trans hprod) (by positivity)
    _ = _ := by ring

lemma sum_range_mul_eq (H n : ℕ) (f : ℕ → ℝ) :
    ∑ l ∈ range (H * n), f l = ∑ lam ∈ range n, ∑ h ∈ range H, f (H * lam + h) := by
  induction n with
  | zero => simp
  | succ n ih => rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ]

lemma geom_inv_exp_le (n : ℕ) : ∑ i ∈ range n, (exp 1)⁻¹ ^ i ≤ exp 1 / (exp 1 - 1) := by
  have he : (2 : ℝ) ≤ exp 1 := by have := add_one_le_exp (1 : ℝ); linarith
  have hx : (exp 1)⁻¹ ≠ 1 := by
    intro h; have := inv_eq_one.mp h; linarith
  have hx1 : (exp 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hx0 : 0 < (exp 1)⁻¹ := by positivity
  rw [geom_sum_eq hx]
  have hpow : 0 ≤ (exp 1)⁻¹ ^ n := by positivity
  have h1 : ((exp 1)⁻¹ ^ n - 1) / ((exp 1)⁻¹ - 1) = (1 - (exp 1)⁻¹ ^ n) / (1 - (exp 1)⁻¹) := by
    rw [← neg_div_neg_eq]; ring_nf
  have h2 : exp 1 / (exp 1 - 1) = 1 / (1 - (exp 1)⁻¹) := by
    field_simp
  rw [h1, h2]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- **[M] Lemma 8.2** (8.3): for `H ≥ 1`, `c, z ∈ ℂ` and every `L`,
`Σ_{l ≤ L} Σ_{k ≤ l} (1 + |c|)^k |Δ^{[k]}(cz, l, H)| / (e(1 + |c|(|z| + 1)/H))^l
  ≤ (e/(e − 1)) e^{H/e}`. -/
theorem sum_genBinom_hasse_le (H : ℕ) (hH : 1 ≤ H) (c z : ℂ) (L : ℕ) :
    ∑ l ∈ range (L + 1), (∑ k ∈ range (l + 1), (1 + ‖c‖) ^ k *
        ‖(hasseDeriv k (genBinom ℂ H l)).eval (c * z)‖) /
      (exp 1 * (1 + ‖c‖ * (‖z‖ + 1) / H)) ^ l ≤ exp 1 / (exp 1 - 1) * exp (H / exp 1) := by
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  have he := exp_pos 1
  set q := ‖c‖ * (‖z‖ + 1) with hq
  have hq0 : 0 ≤ q := by positivity
  set g : ℕ → ℝ := fun l ↦ ((H : ℝ) / exp 1) ^ l / ((H.factorial : ℝ) ^ (l / H) * (l % H).factorial)
    with hg
  have hg0 : ∀ l, 0 ≤ g l := fun l ↦ by simp only [hg]; positivity
  -- each summand is at most `g l`
  have h1 : ∀ l, (∑ k ∈ range (l + 1), (1 + ‖c‖) ^ k *
        ‖(hasseDeriv k (genBinom ℂ H l)).eval (c * z)‖) /
      (exp 1 * (1 + q / H)) ^ l ≤ g l := by
    intro l
    have hden : 0 < (exp 1 * (1 + q / H)) ^ l := by positivity
    have hfac : (0 : ℝ) < (H.factorial : ℝ) ^ (l / H) * (l % H).factorial := by positivity
    have hrw : ((H : ℝ) + q) ^ l / ((H.factorial : ℝ) ^ (l / H) * (l % H).factorial) /
        (exp 1 * (1 + q / H)) ^ l = g l := by
      have key : ((H : ℝ) + q) ^ l / (exp 1 * (1 + q / H)) ^ l = ((H : ℝ) / exp 1) ^ l := by
        rw [← div_pow]; congr 1; field_simp
      simp only [hg]
      calc ((H : ℝ) + q) ^ l / ((H.factorial : ℝ) ^ (l / H) * (l % H).factorial) /
            (exp 1 * (1 + q / H)) ^ l
          = (((H : ℝ) + q) ^ l / (exp 1 * (1 + q / H)) ^ l) /
              ((H.factorial : ℝ) ^ (l / H) * (l % H).factorial) := by ring
        _ = _ := by rw [key]
    rw [← hrw]
    exact div_le_div_of_nonneg_right (sum_hasse_genBinom_le H l hH c z) hden.le
  calc ∑ l ∈ range (L + 1), (∑ k ∈ range (l + 1), (1 + ‖c‖) ^ k *
        ‖(hasseDeriv k (genBinom ℂ H l)).eval (c * z)‖) / (exp 1 * (1 + q / H)) ^ l
      ≤ ∑ l ∈ range (L + 1), g l := sum_le_sum fun l _ ↦ h1 l
    _ ≤ ∑ l ∈ range (H * (L + 1)), g l :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (Nat.le_mul_of_pos_left _ hH))
          fun l _ _ ↦ hg0 l
    _ = ∑ lam ∈ range (L + 1), ∑ h ∈ range H, g (H * lam + h) := sum_range_mul_eq H (L + 1) g
    _ ≤ ∑ lam ∈ range (L + 1), (exp 1)⁻¹ ^ lam * exp (H / exp 1) := by
        refine sum_le_sum fun lam _ ↦ ?_
        have hgl : ∀ h ∈ range H, g (H * lam + h) =
            (((H : ℝ) / exp 1) ^ H / H.factorial) ^ lam * (((H : ℝ) / exp 1) ^ h / h.factorial) := by
          intro h hh
          have hh' : h < H := mem_range.mp hh
          have hdiv : (H * lam + h) / H = lam := by
            rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hh', add_zero]
          have hmod : (H * lam + h) % H = h := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hh']
          simp only [hg, hdiv, hmod]
          rw [pow_add, pow_mul, div_pow]
          ring
        rw [sum_congr rfl hgl, ← mul_sum]
        have hb : ((H : ℝ) / exp 1) ^ H / H.factorial ≤ (exp 1)⁻¹ := by
          have := pow_self_le_exp_mul_factorial H hH
          have hf : (0 : ℝ) < H.factorial := by positivity
          rw [div_pow, div_div, div_le_iff₀ (by positivity)]
          calc (H : ℝ) ^ H ≤ exp ((H : ℝ) - 1) * H.factorial := this
            _ = (exp 1)⁻¹ * (exp 1 ^ H * H.factorial) := by
                rw [← exp_natCast_mul, mul_one, exp_sub, div_eq_mul_inv]; ring
        have hs : ∑ h ∈ range H, ((H : ℝ) / exp 1) ^ h / h.factorial ≤ exp (H / exp 1) :=
          sum_le_exp_of_nonneg (by positivity) H
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hb lam) hs
          (sum_nonneg fun h _ ↦ by positivity) (by positivity)
    _ = (∑ lam ∈ range (L + 1), (exp 1)⁻¹ ^ lam) * exp (H / exp 1) := by rw [sum_mul]
    _ ≤ exp 1 / (exp 1 - 1) * exp (H / exp 1) :=
        mul_le_mul_of_nonneg_right (geom_inv_exp_le _) (by positivity)

end Matveev
