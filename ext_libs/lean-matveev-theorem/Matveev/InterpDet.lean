module

public import Matveev.PlaceSum
public import Matveev.DiscHeight
public import Matveev.InterpFormula
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Algebra.Order.Group.Int.Sum

/-!
# The interpolation determinant ([5] Lemma 7.2)

E. M. Matveev, *On the successive minima of the extended logarithmic height of algebraic numbers*,
Sb. Math. 190:3 (1999), 407–425 (`[M]`'s [5]), Lemma 7.2, p. 419. The method is Laurent's.

Let `γ_1, …, γ_J ∈ K` be distinct and nonzero, with `γ_j = α^{l_j − v}` at every place (real exponents
`l_j, v ∈ ℝ^ι`), `|l_{jk}| ≤ c_k`, and `σ γ_j = exp(z_j − w)` with `|z_j| ≤ Y`. Then, for every `R ≥ 1`,

`0 ≤ D J ln J + J² Σ_k c_k D h(α_k) + s (½ Y R J² − J (J − 1) ln R)`   (`interp_det`),

where `s` is `1` or `2` according as the place of `σ` is real or complex. With `R = 2(J − 1)/(JY)` and
`s X = Σ_k c_k D h(α_k)` this is (7.3) of [5].

The number `Θ = det(γ_j^n)² ∏ γ_j^{−(J−1)}`, which is the square of `det(γ_j^{n − (J−1)/2})`, is not zero, and
the product formula bounds it from below. From above:
* at the finite places by the ultrametric inequality (`nonarch_bound`);
* at the infinite places by Hadamard's inequality (`arch_bound`);
* at the place of `σ`, `det(exp((n − (J−1)/2) z_j ζ))` is an entire function of `ζ` with a zero of order
  at least `J(J − 1)/2` at `0` (`sum_perm_eq_zero`), and the maximum principle on `|ζ| = R` gives the
  factor `R^{−J(J−1)}` (`special_bound`).
-/

@[expose] public section

open Finset Matrix Height AdmissibleAbsValues

namespace Matveev.InterpDet

variable {J : ℕ}

section Sums

lemma sum_fin_cast (J : ℕ) : ∑ n : Fin J, (n : ℝ) = J * (J - 1) / 2 := by
  have h := Finset.sum_range_id_mul_two J
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ (n : ℝ)) J]
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  · have h' : ((∑ i ∈ range J, i : ℕ) : ℝ) * 2 = J * ((J - 1 : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub hJ] at h'
    push_cast at h'
    linarith

/-- `Σ_n |n − (J−1)/2| ≤ J²/4`. -/
lemma sum_abs_le (J : ℕ) : ∑ n : Fin J, |(n : ℝ) - (J - 1) / 2| ≤ (J : ℝ) ^ 2 / 4 := by
  induction J using Nat.strong_induction_on with
  | _ J ih =>
    match J, ih with
    | 0, _ => simp
    | 1, _ => simp
    | (m + 2), ih =>
      have h := ih m (by omega)
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      have e : ∀ n : Fin m, |((Fin.succ (Fin.castSucc n) : Fin (m + 2)) : ℝ) -
          (((m + 2 : ℕ) : ℝ) - 1) / 2| = |(n : ℝ) - ((m : ℝ) - 1) / 2| := fun n ↦ by
        congr 1
        simp
        ring
      simp only [e]
      have e0 : |((0 : Fin (m + 2)) : ℝ) - (((m + 2 : ℕ) : ℝ) - 1) / 2| = ((m : ℝ) + 1) / 2 := by
        rw [abs_of_nonpos] <;> push_cast <;> simp <;> linarith [Nat.cast_nonneg (α := ℝ) m]
      have e1 : |((Fin.succ (Fin.last m) : Fin (m + 2)) : ℝ) - (((m + 2 : ℕ) : ℝ) - 1) / 2| =
          ((m : ℝ) + 1) / 2 := by
        rw [abs_of_nonneg] <;> push_cast <;> simp <;> linarith [Nat.cast_nonneg (α := ℝ) m]
      rw [e0, e1]
      push_cast
      nlinarith

end Sums

section Arch

/-- Hadamard's inequality for `det(u_j^n)`, in the normalized form. -/
lemma arch_bound (u : Fin J → ℂ) (x : Fin J → ℝ) (t X : ℝ) (hu : ∀ j, ‖u j‖ = Real.exp (x j - t))
    (hx : ∀ j, |x j| ≤ X) :
    ‖(vandermonde u).det‖ ^ 2 ≤
      (J : ℝ) ^ J * Real.exp (X * (J : ℝ) ^ 2 / 2) * ∏ j, ‖u j‖ ^ (J - 1) := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  have hX : 0 ≤ X := (abs_nonneg _).trans (hx ⟨0, hJ⟩)
  set T : ℝ := ((J : ℝ) - 1) / 2 with hT
  set M : Matrix (Fin J) (Fin J) ℂ := of fun n j ↦
    ((Real.exp (-(T * x j)) : ℝ) : ℂ) * (((Real.exp (n * t) : ℝ) : ℂ) * (vandermonde u)ᵀ n j) with hM
  have hentry : ∀ n j, ‖M n j‖ ≤ Real.exp (|(n : ℝ) - T| * X) := fun n j ↦ by
    rw [hM, of_apply, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), transpose_apply,
      vandermonde_apply, norm_pow, hu, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add,
      Real.exp_le_exp]
    calc -(T * x j) + ((n : ℝ) * t + (n : ℝ) * (x j - t)) = ((n : ℝ) - T) * x j := by ring
      _ ≤ |((n : ℝ) - T) * x j| := le_abs_self _
      _ = |(n : ℝ) - T| * |x j| := abs_mul _ _
      _ ≤ |(n : ℝ) - T| * X := mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)
  have hH := DiscHeight.norm_det_sq_le M (fun n ↦ Real.exp (|(n : ℝ) - T| * X))
    (fun _ ↦ Real.exp_pos _) hentry
  have hdet : M.det = (∏ j, ((Real.exp (-(T * x j)) : ℝ) : ℂ)) *
      ((∏ n : Fin J, ((Real.exp (n * t) : ℝ) : ℂ)) * (vandermonde u).det) := by
    rw [← det_transpose (vandermonde u),
      ← det_mul_column (fun n : Fin J ↦ ((Real.exp ((n : ℕ) * t) : ℝ) : ℂ)),
      ← det_mul_row (fun j ↦ ((Real.exp (-(T * x j)) : ℝ) : ℂ))]
    rfl
  have hnorm : ‖M.det‖ ^ 2 * ∏ j, ‖u j‖ ^ (J - 1) = ‖(vandermonde u).det‖ ^ 2 := by
    rw [hdet, norm_mul, norm_mul, norm_prod, norm_prod]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hu,
      ← Real.exp_natCast_mul, ← Real.exp_sum]
    rw [mul_pow, mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    have hzero : ((2 : ℕ) : ℝ) * ∑ j, -(T * x j) + ((2 : ℕ) : ℝ) * ∑ n : Fin J, (n : ℝ) * t +
        ∑ j, ((J - 1 : ℕ) : ℝ) * (x j - t) = 0 := by
      rw [← sum_mul, sum_fin_cast, ← mul_sum, sum_sub_distrib, sum_neg_distrib, ← mul_sum,
        Nat.cast_sub hJ]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hT]
      push_cast
      ring
    calc _ = Real.exp (((2 : ℕ) : ℝ) * ∑ j, -(T * x j) + ((2 : ℕ) : ℝ) * ∑ n : Fin J, (n : ℝ) * t +
          ∑ j, ((J - 1 : ℕ) : ℝ) * (x j - t)) * ‖(vandermonde u).det‖ ^ 2 := by
            rw [Real.exp_add, Real.exp_add]; ring
      _ = _ := by rw [hzero, Real.exp_zero, one_mul]
  rw [← hnorm]
  refine mul_le_mul_of_nonneg_right (hH.trans ?_) (prod_nonneg fun j _ ↦ by positivity)
  rw [Fintype.card_fin, ← Real.exp_sum, ← Real.exp_natCast_mul, ← sum_mul]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have h4 := mul_le_mul_of_nonneg_right (sum_abs_le J) hX
  push_cast
  rw [hT]
  linarith

end Arch

section Nonarch

/-- The ultrametric bound for `det(γ_j^n)`, in the normalized form. -/
lemma nonarch_bound {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    (γ : Fin J → K) (x : Fin J → ℝ) (t X : ℝ) (hγ : ∀ j, v (γ j) = Real.exp (x j - t))
    (hx : ∀ j, |x j| ≤ X) :
    v (vandermonde γ).det ^ 2 ≤ Real.exp (X * (J : ℝ) ^ 2 / 2) * ∏ j, v (γ j) ^ (J - 1) := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  have hX : 0 ≤ X := (abs_nonneg _).trans (hx ⟨0, hJ⟩)
  obtain ⟨π, -, hπ⟩ := hv.finset_image_add_of_nonempty
    (fun π : Equiv.Perm (Fin J) ↦ Equiv.Perm.sign π • ∏ i, vandermonde γ (π i) i)
    (univ_nonempty (α := Equiv.Perm (Fin J)))
  rw [← det_apply] at hπ
  have hterm : v (Equiv.Perm.sign π • ∏ i, vandermonde γ (π i) i) =
      Real.exp (∑ i : Fin J, (i : ℝ) * (x (π i) - t)) := by
    have hs : v (Equiv.Perm.sign π • ∏ i, vandermonde γ (π i) i) =
        v (∏ i, vandermonde γ (π i) i) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h, Units.smul_def]
    rw [hs, map_prod, Real.exp_sum]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [vandermonde_apply, map_pow, hγ, ← Real.exp_natCast_mul]
  rw [hterm] at hπ
  have h2 := pow_le_pow_left₀ (v.nonneg _) hπ 2
  refine h2.trans ?_
  simp only [hγ, ← Real.exp_natCast_mul, ← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp]
  set T : ℝ := ((J : ℝ) - 1) / 2 with hT
  have hperm : ∑ j, x j = ∑ i, x (π i) := (Equiv.sum_comp π x).symm
  have hbound : ∑ i : Fin J, ((i : ℝ) - T) * x (π i) ≤ (J : ℝ) ^ 2 / 4 * X := by
    calc ∑ i : Fin J, ((i : ℝ) - T) * x (π i) ≤ ∑ i : Fin J, |(i : ℝ) - T| * X := by
          refine sum_le_sum fun i _ ↦ ?_
          calc ((i : ℝ) - T) * x (π i) ≤ |((i : ℝ) - T) * x (π i)| := le_abs_self _
            _ = |(i : ℝ) - T| * |x (π i)| := abs_mul _ _
            _ ≤ _ := mul_le_mul_of_nonneg_left (hx _) (abs_nonneg _)
      _ = (∑ i : Fin J, |(i : ℝ) - T|) * X := by rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (sum_abs_le J) hX
  have e1 : ∑ i : Fin J, (i : ℝ) * (x (π i) - t) =
      ∑ i : Fin J, ((i : ℝ) - T) * x (π i) + T * ∑ i, x (π i) - (J * (J - 1) / 2) * t := by
    rw [← sum_fin_cast, sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  have e2 : ∑ j, ((J - 1 : ℕ) : ℝ) * (x j - t) = 2 * T * ∑ i, x (π i) - (J * (J - 1)) * t := by
    rw [← mul_sum, sum_sub_distrib, hperm, Nat.cast_sub hJ]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hT]
    push_cast
    ring
  rw [e1, e2]
  push_cast
  linarith

end Nonarch

section Vanishing

/-- If `m + Σ k_n < J(J−1)/2`, then `Σ_π sign(π) c_π^m ∏ (a_n z_{π n})^{k_n} = 0`, where
`c_π = Σ_n a_n z_{π n}`. -/
lemma sum_perm_eq_zero (a z : Fin J → ℂ) (m : ℕ) (k : Fin J → ℕ)
    (h : 2 * (m + ∑ n, k n) < J * (J - 1)) :
    ∑ π : Equiv.Perm (Fin J), (Equiv.Perm.sign π : ℂ) *
      ((∑ n, a n * z (π n)) ^ m * ∏ n, (a n * z (π n)) ^ k n) = 0 := by
  induction m generalizing k with
  | zero =>
    -- two of the exponents are equal, so two rows are proportional
    have hk : ¬ Function.Injective k := fun hinj ↦ by
      have h1 : ∑ n : Fin J, (n : ℕ) ≤ ∑ n, k n := by
        have hinj' : Function.Injective fun n ↦ ((k n : ℕ) : ℤ) := fun x y hxy ↦
          hinj (Int.natCast_inj.mp hxy)
        have hc : (univ.image fun n ↦ ((k n : ℕ) : ℤ)).card = J := by
          rw [card_image_of_injective _ hinj', card_univ, Fintype.card_fin]
        have h2 := Finset.sum_range_le_sum (s := univ.image fun n ↦ ((k n : ℕ) : ℤ)) (c := 0)
          (fun x hx ↦ by
            obtain ⟨n, -, rfl⟩ := mem_image.mp hx
            exact Int.natCast_nonneg _)
        rw [hc, sum_image fun x _ y _ hxy ↦ hinj' hxy] at h2
        simp only [zero_add] at h2
        rw [Fin.sum_univ_eq_sum_range (fun n ↦ n) J]
        have h3 : ((∑ i ∈ range J, i : ℕ) : ℤ) ≤ ((∑ n, k n : ℕ) : ℤ) := by
          push_cast
          exact h2
        exact Int.ofNat_le.mp h3
      have h3 := Finset.sum_range_id_mul_two J
      rw [← Fin.sum_univ_eq_sum_range (fun n ↦ n) J] at h3
      omega
    obtain ⟨n, n', hnn, hne⟩ : ∃ n n', k n = k n' ∧ n ≠ n' := by
      simpa [Function.Injective] using hk
    set A : Matrix (Fin J) (Fin J) ℂ := of fun n j ↦ z j ^ k n with hA
    have hdet : A.det = 0 := det_zero_of_row_eq hne (by
      ext j; simp [hA, hnn])
    have hexp : ∀ π : Equiv.Perm (Fin J), (Equiv.Perm.sign π : ℂ) *
        ((∑ n, a n * z (π n)) ^ 0 * ∏ n, (a n * z (π n)) ^ k n) =
        (∏ n, a n ^ k n) * ((Equiv.Perm.sign π : ℂ) * ∏ n, A n (π n)) := fun π ↦ by
      simp only [pow_zero, one_mul, mul_pow, prod_mul_distrib, hA, of_apply]
      ring
    rw [sum_congr rfl fun π _ ↦ hexp π, ← mul_sum]
    have : A.det = ∑ π : Equiv.Perm (Fin J), (Equiv.Perm.sign π : ℂ) * ∏ n, A n (π n) := by
      rw [← det_transpose, det_apply']
      rfl
    rw [← this, hdet, mul_zero]
  | succ m ih =>
    have hstep : ∀ π : Equiv.Perm (Fin J), (Equiv.Perm.sign π : ℂ) *
        ((∑ n, a n * z (π n)) ^ (m + 1) * ∏ n, (a n * z (π n)) ^ k n) =
        ∑ i, (Equiv.Perm.sign π : ℂ) * ((∑ n, a n * z (π n)) ^ m *
          ∏ n, (a n * z (π n)) ^ (k + Pi.single i 1 : Fin J → ℕ) n) := fun π ↦ by
      have hprod : ∀ i, ∏ n, (a n * z (π n)) ^ (k + Pi.single i 1 : Fin J → ℕ) n =
          (a i * z (π i)) * ∏ n, (a n * z (π n)) ^ k n := fun i ↦ by
        simp only [Pi.add_apply, pow_add, prod_mul_distrib]
        rw [mul_comm]
        congr 1
        rw [Finset.prod_eq_single i]
        · simp
        · intro j _ hj; simp [hj]
        · simp
      simp only [hprod]
      rw [pow_succ, ← mul_sum, ← mul_sum, ← sum_mul]
      ring
    rw [sum_congr rfl fun π _ ↦ hstep π, sum_comm]
    refine sum_eq_zero fun i _ ↦ ih _ ?_
    have : ∑ n, (k + Pi.single i 1 : Fin J → ℕ) n = ∑ n, k n + 1 := by
      simp [sum_add_distrib]
    rw [this]
    omega

/-- A sum of exponentials `Σ s_π exp(c_π ζ)` whose moments of order `< m` vanish is `ζ^m` times an entire
function. -/
lemma exists_pow_mul {ι : Type*} (S : Finset ι) (s c : ι → ℂ) (m : ℕ)
    (h : ∀ k < m, ∑ π ∈ S, s π * c π ^ k = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ ζ, ∑ π ∈ S, s π * Complex.exp (c π * ζ) = ζ ^ m * g ζ := by
  set f : ℂ → ℂ := fun ζ ↦ ∑ π ∈ S, s π * Complex.exp (c π * ζ) with hf
  have hd : Differentiable ℂ f := by
    intro ζ
    fun_prop
  have hder : ∀ k, iteratedDeriv k f = fun ζ ↦ ∑ π ∈ S, s π * c π ^ k * Complex.exp (c π * ζ) := by
    intro k
    induction k with
    | zero => simp [hf]
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      funext ζ
      have hfun : ∀ π ∈ S, HasDerivAt (fun ζ ↦ s π * c π ^ k * Complex.exp (c π * ζ))
          (s π * c π ^ (k + 1) * Complex.exp (c π * ζ)) ζ := fun π _ ↦ by
        have h1 : HasDerivAt (fun ζ ↦ c π * ζ) (c π) ζ := by
          simpa using (hasDerivAt_id ζ).const_mul (c π)
        have h2 := (h1.cexp).const_mul (s π * c π ^ k)
        convert h2 using 1
        ring
      exact (HasDerivAt.fun_sum hfun).deriv
  obtain ⟨g, hg, hfg⟩ := InterpFormula.exists_taylor hd 0 m
  refine ⟨g, hg, fun ζ ↦ ?_⟩
  have h0 : ∑ τ ∈ range m, iteratedDeriv τ f 0 / τ.factorial * (ζ - 0) ^ τ = 0 := by
    refine sum_eq_zero fun τ hτ ↦ ?_
    rw [hder]
    simp [h τ (mem_range.mp hτ)]
  have := hfg ζ
  rw [h0, zero_add, sub_zero] at this
  exact this

end Vanishing

section Special

/-- The bound at the place of `σ`: the maximum principle. -/
lemma special_bound (z : Fin J → ℂ) (w : ℂ) {Y R : ℝ} (hz : ∀ j, ‖z j‖ ≤ Y) (hR : 1 ≤ R) :
    ‖(vandermonde fun j ↦ Complex.exp (z j - w)).det‖ ^ 2 ≤
      (J : ℝ) ^ J * Real.exp (Y * R * (J : ℝ) ^ 2 / 2) * (R ^ (J * (J - 1)))⁻¹ *
        ∏ j, ‖Complex.exp (z j - w)‖ ^ (J - 1) := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  have hY : 0 ≤ Y := (norm_nonneg _).trans (hz ⟨0, hJ⟩)
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  set T : ℂ := ((J : ℂ) - 1) / 2 with hT
  have hTR : ∀ n : Fin J, ‖((n : ℕ) : ℂ) - T‖ = |(n : ℝ) - ((J : ℝ) - 1) / 2| := fun n ↦ by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    congr 1
    rw [hT]
    push_cast
    rfl
  -- the entire function
  set A : ℂ → Matrix (Fin J) (Fin J) ℂ := fun ζ ↦ of fun n j ↦
    Complex.exp ((((n : ℕ) : ℂ) - T) * z j * ζ) with hA
  have hG : ∀ ζ, (A ζ).det = ∑ π : Equiv.Perm (Fin J), (Equiv.Perm.sign π : ℂ) *
      Complex.exp ((∑ n : Fin J, (((n : ℕ) : ℂ) - T) * z (π n)) * ζ) := fun ζ ↦ by
    rw [← det_transpose, det_apply']
    refine sum_congr rfl fun π _ ↦ ?_
    congr 1
    rw [sum_mul, Complex.exp_sum]
    rfl
  have hm2 : 2 * (J * (J - 1) / 2) = J * (J - 1) := by
    rw [Nat.mul_comm 2]
    exact Nat.div_mul_cancel (Nat.even_mul_pred_self J).two_dvd
  set m := J * (J - 1) / 2 with hm
  obtain ⟨g, hg, hfg⟩ := exists_pow_mul (univ : Finset (Equiv.Perm (Fin J)))
    (fun π ↦ (Equiv.Perm.sign π : ℂ)) (fun π ↦ ∑ n : Fin J, (((n : ℕ) : ℂ) - T) * z (π n)) m
    (fun k hk ↦ by
      have := sum_perm_eq_zero (fun n ↦ ((n : ℕ) : ℂ) - T) z k 0 (by
        simp only [Pi.zero_apply, sum_const_zero, add_zero]
        omega)
      simpa using this)
  have hGg : ∀ ζ, (A ζ).det = ζ ^ m * g ζ := fun ζ ↦ (hG ζ).trans (hfg ζ)
  -- the bound on the circle
  set C : ℝ := (J : ℝ) ^ J * Real.exp (Y * R * (J : ℝ) ^ 2 / 2) with hC
  have hC0 : 0 ≤ C := by positivity
  have hcirc : ∀ ζ : ℂ, ‖ζ‖ = R → ‖(A ζ).det‖ ^ 2 ≤ C := fun ζ hζ ↦ by
    have hH := DiscHeight.norm_det_sq_le (A ζ)
      (fun n ↦ Real.exp (|(n : ℝ) - ((J : ℝ) - 1) / 2| * (Y * R))) (fun _ ↦ Real.exp_pos _)
      (fun n j ↦ by
        change ‖Complex.exp ((((n : ℕ) : ℂ) - T) * z j * ζ)‖ ≤ _
        rw [Complex.norm_exp, Real.exp_le_exp]
        calc ((((n : ℕ) : ℂ) - T) * z j * ζ).re ≤ ‖(((n : ℕ) : ℂ) - T) * z j * ζ‖ := Complex.re_le_norm _
          _ = |(n : ℝ) - ((J : ℝ) - 1) / 2| * (‖z j‖ * R) := by
              rw [norm_mul, norm_mul, hTR, hζ, mul_assoc]
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              exact mul_le_mul_of_nonneg_right (hz j) hR0.le)
    refine hH.trans ?_
    rw [Fintype.card_fin, ← Real.exp_sum, ← Real.exp_natCast_mul, ← sum_mul, hC]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have h4 := mul_le_mul_of_nonneg_right (sum_abs_le J) (mul_nonneg hY hR0.le)
    push_cast
    linarith
  -- the maximum principle for `g`
  have hg1 : ‖g 1‖ ≤ √C * (R ^ m)⁻¹ := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0 : ℂ) R)
      Metric.isBounded_ball hg.diffContOnCl (fun ζ hζ ↦ ?_) ?_
    · rw [frontier_ball _ hR0.ne', mem_sphere_zero_iff_norm] at hζ
      have h1 : ‖(A ζ).det‖ ≤ √C := Real.le_sqrt_of_sq_le (hcirc ζ hζ)
      rw [hGg, norm_mul, norm_pow, hζ] at h1
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hR0 m), mul_comm]
      exact h1
    · rw [closure_ball _ hR0.ne', mem_closedBall_zero_iff]
      simpa using hR
  have hA1 : ‖(A 1).det‖ ^ 2 ≤ C * (R ^ (J * (J - 1)))⁻¹ := by
    rw [hGg, one_pow, one_mul]
    calc ‖g 1‖ ^ 2 ≤ (√C * (R ^ m)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hg1 2
      _ = C * (R ^ (J * (J - 1)))⁻¹ := by
          rw [mul_pow, Real.sq_sqrt hC0, inv_pow, ← pow_mul, mul_comm m 2, hm2]
  -- the relation with the Vandermonde determinant
  have hdet : (A 1).det = (∏ j, Complex.exp (-(T * z j))) *
      ((∏ n : Fin J, Complex.exp ((n : ℕ) * w)) *
        (vandermonde fun j ↦ Complex.exp (z j - w)).det) := by
    rw [← det_transpose (vandermonde _),
      ← det_mul_column (fun n : Fin J ↦ Complex.exp ((n : ℕ) * w)),
      ← det_mul_row (fun j ↦ Complex.exp (-(T * z j)))]
    congr 1
    ext n j
    simp only [hA, of_apply, transpose_apply, vandermonde_apply, ← Complex.exp_natCast_mul,
      ← Complex.exp_add]
    congr 1
    ring
  have hnorm : ‖(A 1).det‖ ^ 2 * ∏ j, ‖Complex.exp (z j - w)‖ ^ (J - 1) =
      ‖(vandermonde fun j ↦ Complex.exp (z j - w)).det‖ ^ 2 := by
    rw [hdet, norm_mul, norm_mul, norm_prod, norm_prod]
    simp only [Complex.norm_exp, ← Real.exp_natCast_mul, ← Real.exp_sum]
    rw [mul_pow, mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    have hre1 : ∀ j, (-(T * z j)).re = -(((J : ℝ) - 1) / 2 * (z j).re) := fun j ↦ by
      have : T = (((((J : ℝ) - 1) / 2 : ℝ)) : ℂ) := by rw [hT]; push_cast; rfl
      rw [this, Complex.neg_re, Complex.re_ofReal_mul]
    have hre2 : ∀ n : Fin J, (((n : ℕ) : ℂ) * w).re = (n : ℝ) * w.re := fun n ↦ by
      rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    have hzero : ((2 : ℕ) : ℝ) * ∑ j, (-(T * z j)).re +
        ((2 : ℕ) : ℝ) * ∑ n : Fin J, (((n : ℕ) : ℂ) * w).re +
        ∑ j, ((J - 1 : ℕ) : ℝ) * (z j - w).re = 0 := by
      simp only [hre1, hre2, Complex.sub_re]
      rw [← sum_mul, sum_fin_cast, ← mul_sum, sum_sub_distrib, sum_neg_distrib, ← mul_sum,
        Nat.cast_sub hJ]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    calc _ = Real.exp (((2 : ℕ) : ℝ) * ∑ j, (-(T * z j)).re +
          ((2 : ℕ) : ℝ) * ∑ n : Fin J, (((n : ℕ) : ℂ) * w).re +
          ∑ j, ((J - 1 : ℕ) : ℝ) * (z j - w).re) *
          ‖(vandermonde fun j ↦ Complex.exp (z j - w)).det‖ ^ 2 := by
            rw [Real.exp_add, Real.exp_add]; ring
      _ = _ := by rw [hzero, Real.exp_zero, one_mul]
  rw [← hnorm]
  exact mul_le_mul_of_nonneg_right hA1 (prod_nonneg fun j _ ↦ by positivity)

end Special

section Main

variable {K : Type*} [Field K] [NumberField K]

/-- Comparison of sums over places, where the bound is only known at the places. -/
lemma placeSum_mono_places {f g : AbsoluteValue K ℝ → ℝ} (hf : FinNA f) (hg : FinNA g)
    (hA : ∀ v ∈ archAbsVal (K := K), f v ≤ g v) (hF : ∀ v : nonarchAbsVal (K := K), f v.val ≤ g v.val) :
    placeSum f ≤ placeSum g :=
  add_le_add (Multiset.sum_map_le_sum_map _ _ hA) (finsum_le_finsum hf hg hF)

open scoped Classical in
/-- A function on the infinite places, extended by `0`. -/
noncomputable def ext (f : NumberField.InfinitePlace K → ℝ) (v : AbsoluteValue K ℝ) : ℝ :=
  ∑ u : NumberField.InfinitePlace K, if u.val = v then f u else 0

lemma ext_val (f : NumberField.InfinitePlace K → ℝ) (u : NumberField.InfinitePlace K) :
    ext f u.val = f u := by
  classical
  rw [ext, Finset.sum_eq_single u]
  · simp
  · intro u' _ h
    rw [ite_eq_right]
    exact fun h' ↦ h (Subtype.ext h')
  · simp

lemma ext_nonarch (f : NumberField.InfinitePlace K → ℝ) (v : nonarchAbsVal (K := K)) :
    ext f v.val = 0 := by
  classical
  refine sum_eq_zero fun u _ ↦ ?_
  rw [ite_eq_right]
  intro hu
  have h2 : u.val (2 : K) = 2 := by
    have h := NumberField.InfinitePlace.norm_embedding_eq u (2 : K)
    rw [map_ofNat] at h
    have h' : u.val (2 : K) = ‖(2 : ℂ)‖ := h.symm
    rw [h']
    simp
  have h1 : v.val ((2 : ℕ) : K) ≤ 1 :=
    IsNonarchimedean.apply_natCast_le_one (by simp) v.val.map_one
      (AdmissibleAbsValues.isNonarchimedean _ v.prop)
  rw [hu] at h2
  push_cast at h1
  rw [h2] at h1
  norm_num at h1

lemma ext_finNA (f : NumberField.InfinitePlace K → ℝ) : FinNA (ext f) := by
  refine Set.Finite.subset Set.finite_empty fun v hv ↦ ?_
  exact hv (ext_nonarch f v)

/-- The sum over the places of a function supported at the infinite places. -/
lemma placeSum_ext (f : NumberField.InfinitePlace K → ℝ) :
    placeSum (ext f) = ∑ v : NumberField.InfinitePlace K, v.mult * f v := by
  have hfin : ∑ᶠ v : nonarchAbsVal (K := K), ext f v.val = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun v ↦ ext_nonarch f v
  rw [placeSum, hfin, add_zero, NumberField.sum_archAbsVal_eq]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [ext_val, nsmul_eq_mul]

open scoped Classical in
/-- **[5] Lemma 7.2.** See the module docstring. -/
theorem interp_det (σ : K →+* ℂ) {ι : Type*} [Fintype ι] (α : ι → K) (hα : ∀ k, α k ≠ 0)
    (γ : Fin J → K) (hγ0 : ∀ j, γ j ≠ 0) (hγ : Function.Injective γ)
    (l : Fin J → ι → ℝ) (v₀ : ι → ℝ)
    (hlog : ∀ j, ∀ v : AbsoluteValue K ℝ,
      Real.log (v (γ j)) = ∑ k, (l j k - v₀ k) * Real.log (v (α k)))
    (c : ι → ℝ) (hc : ∀ j k, |l j k| ≤ c k)
    (z : Fin J → ℂ) (w : ℂ) (hz : ∀ j, Complex.exp (z j - w) = σ (γ j))
    {Y R : ℝ} (hY : ∀ j, ‖z j‖ ≤ Y) (hR : 1 ≤ R) :
    0 ≤ (Module.finrank ℚ K : ℝ) * (J * Real.log J) +
        (J : ℝ) ^ 2 * ∑ k, c k * logHeight₁ (α k) +
      (NumberField.InfinitePlace.mk σ).mult *
        (Y * R * (J : ℝ) ^ 2 / 2 - J * (J - 1) * Real.log R) := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  have hc0 : ∀ k, 0 ≤ c k := fun k ↦ (abs_nonneg _).trans (hc ⟨0, hJ⟩ k)
  -- the number `Θ`
  have hdet0 : (vandermonde γ).det ≠ 0 := det_vandermonde_ne_zero_iff.mpr hγ
  have hP0 : ∏ j, γ j ^ (J - 1) ≠ 0 := prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hγ0 j)
  set Θ : K := (vandermonde γ).det ^ 2 / ∏ j, γ j ^ (J - 1) with hΘ
  have hΘ0 : Θ ≠ 0 := div_ne_zero (pow_ne_zero _ hdet0) hP0
  have hlogΘ : ∀ (v : AbsoluteValue K ℝ) (B : ℝ),
      v (vandermonde γ).det ^ 2 ≤ Real.exp B * ∏ j, v (γ j) ^ (J - 1) → Real.log (v Θ) ≤ B := by
    intro v B h
    have hpos : 0 < ∏ j, v (γ j) ^ (J - 1) := prod_pos fun j _ ↦ pow_pos (v.pos (hγ0 j)) _
    rw [Real.log_le_iff_le_exp (v.pos hΘ0), hΘ, map_div₀, map_pow, map_prod]
    simp only [map_pow]
    rwa [div_le_iff₀ hpos]
  -- the coordinates at a place
  set x : AbsoluteValue K ℝ → Fin J → ℝ := fun v j ↦ ∑ k, l j k * Real.log (v (α k)) with hx
  set t : AbsoluteValue K ℝ → ℝ := fun v ↦ ∑ k, v₀ k * Real.log (v (α k)) with ht
  set X : AbsoluteValue K ℝ → ℝ := fun v ↦ ∑ k, c k * |Real.log (v (α k))| with hX
  have hvγ : ∀ v j, v (γ j) = Real.exp (x v j - t v) := fun v j ↦ by
    rw [← Real.exp_log (v.pos (hγ0 j)), hlog, hx, ht]
    congr 1
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun k _ ↦ by ring
  have hxX : ∀ v j, |x v j| ≤ X v := fun v j ↦ by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hc j k) (abs_nonneg _)
  have hX0 : ∀ v, 0 ≤ X v := fun v ↦ sum_nonneg fun k _ ↦ mul_nonneg (hc0 k) (abs_nonneg _)
  -- the bounds at the places
  set E : ℝ := Y * R * (J : ℝ) ^ 2 / 2 - J * (J - 1) * Real.log R with hE
  set a : NumberField.InfinitePlace K → ℝ := fun v ↦
    J * Real.log J + if v = NumberField.InfinitePlace.mk σ then E else 0 with ha
  set g : AbsoluteValue K ℝ → ℝ := fun v ↦ ((J : ℝ) ^ 2 / 2) * X v + ext a v with hg
  have hJJ : (J : ℝ) ^ J = Real.exp (J * Real.log J) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hJR, Real.rpow_natCast]
  have hmkτ : ∀ τ : K →+* ℂ, ∀ y : K, (NumberField.InfinitePlace.mk τ).val y = ‖τ y‖ := fun τ y ↦
    NumberField.InfinitePlace.apply τ y
  have hgen : ∀ v : NumberField.InfinitePlace K,
      Real.log (v.val Θ) ≤ (J : ℝ) ^ 2 / 2 * X v.val + J * Real.log J := by
    intro v
    refine hlogΘ _ _ ?_
    have hv : ∀ y : K, v.val y = ‖v.embedding y‖ := fun y ↦
      (NumberField.InfinitePlace.norm_embedding_eq v y).symm
    have h := arch_bound (fun j ↦ v.embedding (γ j)) (x v.val) (t v.val) (X v.val)
      (fun j ↦ by rw [← hv]; exact hvγ _ _) (hxX _)
    have hmap : (vandermonde fun j ↦ v.embedding (γ j)).det = v.embedding (vandermonde γ).det := by
      rw [RingHom.map_det]
      congr 1
      ext i j
      simp [vandermonde_apply]
    rw [hmap, ← hv, hJJ, ← Real.exp_add] at h
    simp only [← hv] at h
    convert h using 3
    ring
  have hspec : Real.log ((NumberField.InfinitePlace.mk σ).val Θ) ≤ J * Real.log J + E := by
    refine hlogΘ _ _ ?_
    have h := special_bound z w hY hR
    have hmap : (vandermonde fun j ↦ Complex.exp (z j - w)).det = σ (vandermonde γ).det := by
      rw [RingHom.map_det]
      congr 1
      ext i j
      simp [vandermonde_apply, hz]
    have hRpow : (R ^ (J * (J - 1)))⁻¹ = Real.exp (-(J * (J - 1) * Real.log R)) := by
      rw [← Real.exp_log (pow_pos hR0 (J * (J - 1))), ← Real.exp_neg, Real.log_pow, Nat.cast_mul,
        Nat.cast_sub hJ, Nat.cast_one]
    rw [hmap, hJJ, hRpow, ← Real.exp_add, ← Real.exp_add] at h
    simp only [hz] at h
    simp only [hmkτ]
    convert h using 3
    rw [hE]
    ring
  have hA : ∀ v ∈ archAbsVal (K := K), Real.log (v Θ) ≤ g v := by
    intro v hv
    obtain ⟨u, rfl⟩ := NumberField.isInfinitePlace_iff v |>.mp
      (NumberField.mem_multisetInfinitePlace.mp hv)
    rw [hg]
    simp only [ext_val, ha]
    by_cases h : u = NumberField.InfinitePlace.mk σ
    · rw [ite_eq_left h]
      have h1 := hspec
      rw [← h] at h1
      have h2 : 0 ≤ (J : ℝ) ^ 2 / 2 * X u.val := mul_nonneg (by positivity) (hX0 _)
      linarith
    · rw [ite_eq_right h, add_zero]
      exact hgen u
  have hF : ∀ v : nonarchAbsVal (K := K), Real.log (v.val Θ) ≤ g v.val := by
    intro v
    have h1 := nonarch_bound v.val (AdmissibleAbsValues.isNonarchimedean _ v.prop) γ (x v.val) (t v.val)
      (X v.val) (hvγ _) (hxX _)
    have h2 := hlogΘ v.val (X v.val * (J : ℝ) ^ 2 / 2) h1
    rw [hg]
    simp only [ext_nonarch, add_zero]
    linarith
  -- sum over the places
  have hXfin : FinNA X := FinNA.sum univ fun k _ ↦
    (FinNA.comp (hα k) (φ := fun y ↦ |Real.log y|) (by simp)).const_mul (c k)
  have hafin := ext_finNA a
  have hsum := placeSum_mono_places (FinNA.comp hΘ0 (φ := Real.log) Real.log_one)
    ((hXfin.const_mul ((J : ℝ) ^ 2 / 2)).add hafin) hA hF
  rw [placeSum_log hΘ0, placeSum_add (hXfin.const_mul _) hafin, placeSum_const_mul,
    placeSum_ext] at hsum
  have hXsum : placeSum X = ∑ k, c k * (2 * logHeight₁ (α k)) := by
    rw [hX, placeSum_sum univ fun k _ ↦
      (FinNA.comp (hα k) (φ := fun y ↦ |Real.log y|) (by simp)).const_mul (c k)]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [placeSum_const_mul, placeSum_abs_log (hα k)]
  have hasum : ∑ v : NumberField.InfinitePlace K, (v.mult : ℝ) * a v =
      Module.finrank ℚ K * (J * Real.log J) + (NumberField.InfinitePlace.mk σ).mult * E := by
    simp only [ha, mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    rw [← sum_mul]
    congr 2
    exact_mod_cast NumberField.InfinitePlace.sum_mult_eq (K := K)
  rw [hXsum, hasum] at hsum
  have hX2 : (J : ℝ) ^ 2 / 2 * ∑ k, c k * (2 * logHeight₁ (α k)) =
      (J : ℝ) ^ 2 * ∑ k, c k * logHeight₁ (α k) := by
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [hX2] at hsum
  linarith

end Main

end Matveev.InterpDet
