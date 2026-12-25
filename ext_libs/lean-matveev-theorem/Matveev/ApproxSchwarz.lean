module

public import Matveev.Schwarz
public import Matveev.OrderOfVanishing
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# The Schwarz lemma with approximate zeros

Blueprint C7 (Baker, *Transcendental Number Theory*, Ch. 3, formula (8); Matveev §16). Our Schwarz
lemma (`Matveev/Schwarz.lean`) needs exact zeros. In Baker's effective argument the auxiliary
function only has *small* derivatives at the interpolation points. We reduce to the exact case by
subtracting a Hermite interpolation polynomial `T` (no residue theorem needed):

* For each point `a ∈ Z`, let `Π_a = ∏_{b ∈ Z, b ≠ a} (X − b)^s` and `G_a = 1/Π_a` (analytic on the
  disc of radius `1` around `a` when the points are `1`-separated). Let `t_a` be the Taylor
  polynomial of degree `< s` of `f · G_a` at `a`, and `T = Σ_a Π_a · t_a(X − a)`.
* `f − T` vanishes to order `≥ s` at every `a ∈ Z` (`iteratedDeriv_sub_hermite_eq_zero`). Near `a`,
  `f − T = Π_a (f G_a − t_a(X − a)) − Σ_{b ≠ a} Π_b t_b(X − b)`, and every `Π_b` with `b ≠ a`
  contains `(X − a)^s`.
* If `|f^{(m)}(a)| ≤ ε` for `m < s`, Leibniz' rule and Cauchy's estimate for `G_a` on the circle
  of radius `½` bound the coefficients of `t_a`, and hence `|T| ≤ E = 2 ε s |Z| (4R)^{s|Z|}` on
  `|z| ≤ R` (`norm_hermite_le`).

**Approximate Schwarz lemma** (`norm_le_of_approx_zeros`): if moreover `|f| ≤ M` on `|z| ≤ R`, the
points lie in `|z| ≤ ρ` and `3ρ < R`, then for `|w| ≤ ρ`,

`|f(w)| ≤ (M + E) (2ρ/(R − ρ))^{s |Z|} + E`.
-/

@[expose] public section

open Metric Polynomial Finset

namespace Matveev

/-! ### Derivatives of shifted polynomials and Taylor remainders -/

/-- Polynomial functions are smooth. -/
lemma polyCD (p : Polynomial ℂ) {n : WithTop ℕ∞} : ContDiff ℂ n (fun z ↦ p.eval z) :=
  Differentiable.contDiff p.differentiable

/-- `(d/dz)^m p(z − a) = p^{(m)}(z − a)`. -/
lemma iteratedDeriv_eval_sub (p : Polynomial ℂ) (a : ℂ) (m : ℕ) :
    iteratedDeriv m (fun z ↦ p.eval (z - a)) = fun z ↦ (derivative^[m] p).eval (z - a) := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ']
    have hd : deriv (fun z ↦ p.eval (z - a)) = fun z ↦ (derivative p).eval (z - a) := by
      funext z
      have h := (p.hasDerivAt (z - a)).comp z ((hasDerivAt_id z).sub_const a)
      exact h.deriv.trans (by simp)
    rw [hd, ih, Function.iterate_succ_apply]

/-- `(d/dz)^m p(z − a)` at `z = a` is `m! · [X^m] p`. -/
lemma iteratedDeriv_eval_sub_self (p : Polynomial ℂ) (a : ℂ) (m : ℕ) :
    iteratedDeriv m (fun z ↦ p.eval (z - a)) a = m.factorial * p.coeff m := by
  rw [iteratedDeriv_eval_sub]
  simp only [sub_self]
  rw [ ← coeff_zero_eq_eval_zero, coeff_iterate_derivative,
    zero_add, Nat.descFactorial_self, nsmul_eq_mul]

lemma contDiff_eval_sub (p : Polynomial ℂ) (a : ℂ) {n : WithTop ℕ∞} :
    ContDiff ℂ n (fun z ↦ p.eval (z - a)) :=
  Differentiable.contDiff (p.differentiable.comp (differentiable_id.sub_const a))

/-- The Taylor polynomial of degree `< s` of `h` at `a`, as a polynomial in `X = z − a`. -/
noncomputable def taylorPoly (h : ℂ → ℂ) (a : ℂ) (s : ℕ) : Polynomial ℂ :=
  ∑ n ∈ range s, C (iteratedDeriv n h a / n.factorial) * X ^ n

lemma coeff_taylorPoly (h : ℂ → ℂ) (a : ℂ) {s m : ℕ} (hm : m < s) :
    (taylorPoly h a s).coeff m = iteratedDeriv m h a / m.factorial := by
  rw [taylorPoly, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  simp [hm]

/-- The Taylor remainder `h − t(z − a)` has vanishing derivatives of order `< s` at `a`. -/
lemma iteratedDeriv_sub_taylorPoly_eq_zero {h : ℂ → ℂ} {a : ℂ} (hh : AnalyticAt ℂ h a)
    {s m : ℕ} (hm : m < s) :
    iteratedDeriv m (fun z ↦ h z - (taylorPoly h a s).eval (z - a)) a = 0 := by
  have h1 := iteratedDeriv_eval_sub_self (taylorPoly h a s) a m
  rw [coeff_taylorPoly h a hm] at h1
  have hm0 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  change iteratedDeriv m (h - fun z ↦ (taylorPoly h a s).eval (z - a)) a = 0
  rw [iteratedDeriv_sub hh.contDiffAt (contDiff_eval_sub _ a).contDiffAt, h1, mul_div_assoc',
    mul_div_cancel_left₀ _ hm0, sub_self]

/-- If all derivatives of order `≤ m` of `R` vanish at `a`, so does the `m`-th derivative of
`P · R` (Leibniz). -/
lemma iteratedDeriv_mul_eq_zero {P R : ℂ → ℂ} {a : ℂ} {m : ℕ} (hP : ContDiffAt ℂ m P a)
    (hR : ContDiffAt ℂ m R a) (hz : ∀ i ≤ m, iteratedDeriv i R a = 0) :
    iteratedDeriv m (fun z ↦ P z * R z) a = 0 := by
  rw [iteratedDeriv_fun_mul hP hR]
  exact sum_eq_zero fun i _ ↦ by rw [hz (m - i) (Nat.sub_le m i), mul_zero]

/-- `(z − a)^s Q(z)` has vanishing derivatives of order `< s` at `a`. -/
lemma iteratedDeriv_sub_pow_mul_eq_zero {Q : ℂ → ℂ} {a : ℂ} {s m : ℕ} (hQ : ContDiffAt ℂ m Q a)
    (hm : m < s) : iteratedDeriv m (fun z ↦ Q z * (z - a) ^ s) a = 0 := by
  have e : (fun z : ℂ ↦ (z - a) ^ s) = fun z ↦ (X ^ s : Polynomial ℂ).eval (z - a) := by
    funext z; simp
  refine iteratedDeriv_mul_eq_zero hQ ?_ fun i hi ↦ ?_
  · rw [e]; exact (contDiff_eval_sub _ a).contDiffAt
  · simp [e, iteratedDeriv_eval_sub_self, coeff_X_pow, show i ≠ s by omega]

/-! ### The Hermite interpolant -/

section Hermite

variable (f : ℂ → ℂ) (Z : Finset ℂ) (s : ℕ)

/-- `Π_a = ∏_{b ∈ Z, b ≠ a} (X − b)^s`. -/
noncomputable def hermitePi (a : ℂ) : Polynomial ℂ := ∏ b ∈ Z.erase a, (X - C b) ^ s

/-- `G_a = 1/Π_a`. -/
noncomputable def hermiteG (a : ℂ) (z : ℂ) : ℂ := ((hermitePi Z s a).eval z)⁻¹

/-- The Taylor polynomial of degree `< s` of `f · G_a` at `a`. -/
noncomputable def hermiteT (a : ℂ) : Polynomial ℂ := taylorPoly (fun z ↦ f z * hermiteG Z s a z) a s

/-- The Hermite interpolant `T = Σ_a Π_a · t_a(X − a)`. -/
noncomputable def hermite : Polynomial ℂ :=
  ∑ a ∈ Z, hermitePi Z s a * (hermiteT f Z s a).comp (X - C a)

variable {Z}

/-- Separation: distinct points of `Z` are at distance `≥ 1`. -/
def Separated (Z : Finset ℂ) : Prop := ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → 1 ≤ ‖a - b‖

lemma eval_hermitePi_ne_zero (hsep : Separated Z) {a : ℂ} (ha : a ∈ Z) {z : ℂ}
    (hz : ‖z - a‖ < 1) : (hermitePi Z s a).eval z ≠ 0 := by
  rw [hermitePi, eval_prod, prod_ne_zero_iff]
  intro b hb
  obtain ⟨hba, hbZ⟩ := mem_erase.mp hb
  rw [eval_pow, eval_sub, eval_X, eval_C]
  refine pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ ?_)
  rw [h] at hz
  have := hsep b hbZ a ha hba
  linarith

lemma analyticAt_hermiteG (hsep : Separated Z) {a : ℂ} (ha : a ∈ Z) {z : ℂ}
    (hz : ‖z - a‖ < 1) : AnalyticAt ℂ (hermiteG Z s a) z :=
  ((hermitePi Z s a).differentiable.analyticAt z).inv (eval_hermitePi_ne_zero s hsep ha hz)

variable {f}

/-- **The interpolation property.** `f − T` has vanishing derivatives of order `< s` at every
point of `Z`. -/
theorem iteratedDeriv_sub_hermite_eq_zero (hf : Differentiable ℂ f) (hsep : Separated Z)
    {a : ℂ} (ha : a ∈ Z) {m : ℕ} (hm : m < s) :
    iteratedDeriv m (fun z ↦ f z - (hermite f Z s).eval z) a = 0 := by
  classical
  set Pa := hermitePi Z s a
  set h : ℂ → ℂ := fun z ↦ f z * hermiteG Z s a z
  have hG : AnalyticAt ℂ (hermiteG Z s a) a := analyticAt_hermiteG s hsep ha (by simp)
  have hh : AnalyticAt ℂ h a := (hf.analyticAt a).mul hG
  -- the germ of `f − T` at `a`
  have hgerm : (fun z ↦ f z - (hermite f Z s).eval z) =ᶠ[nhds a]
      fun z ↦ Pa.eval z * (h z - (hermiteT f Z s a).eval (z - a)) -
        ∑ b ∈ Z.erase a, (hermitePi Z s b).eval z * (hermiteT f Z s b).eval (z - b) := by
    have hball : ball a 1 ∈ nhds a := ball_mem_nhds a one_pos
    filter_upwards [hball] with z hz
    rw [mem_ball, dist_eq_norm] at hz
    have hne := eval_hermitePi_ne_zero s hsep ha hz
    rw [hermite, eval_finsetSum, ← add_sum_erase Z _ ha]
    simp only [eval_mul, eval_comp, eval_sub, eval_X, eval_C, h, hermiteG]
    rw [mul_sub, ← mul_assoc, mul_comm (Pa.eval z) (f z), mul_assoc, mul_inv_cancel₀ hne, mul_one]
    ring
  rw [hgerm.iteratedDeriv_eq]
  have hc1 : ContDiffAt ℂ m (fun z ↦ Pa.eval z * (h z - (hermiteT f Z s a).eval (z - a))) a :=
    ((polyCD Pa).contDiffAt).mul (hh.contDiffAt.sub (contDiff_eval_sub _ a).contDiffAt)
  have hc2 : ∀ b ∈ Z.erase a, ContDiffAt ℂ m
      (fun z ↦ (hermitePi Z s b).eval z * (hermiteT f Z s b).eval (z - b)) a := fun b _ ↦
    ((polyCD (hermitePi Z s b)).mul (contDiff_eval_sub _ b)).contDiffAt
  change iteratedDeriv m ((fun z ↦ Pa.eval z * (h z - (hermiteT f Z s a).eval (z - a))) -
    fun z ↦ ∑ b ∈ Z.erase a, (hermitePi Z s b).eval z * (hermiteT f Z s b).eval (z - b)) a = 0
  rw [iteratedDeriv_sub hc1 (ContDiffAt.sum hc2), iteratedDeriv_fun_sum hc2]
  have hfirst : iteratedDeriv m
      (fun z ↦ Pa.eval z * (h z - (hermiteT f Z s a).eval (z - a))) a = 0 :=
    iteratedDeriv_mul_eq_zero (polyCD Pa).contDiffAt
      (hh.contDiffAt.sub (contDiff_eval_sub _ a).contDiffAt)
      fun i hi ↦ iteratedDeriv_sub_taylorPoly_eq_zero hh (by omega)
  rw [hfirst, zero_sub, neg_eq_zero]
  refine sum_eq_zero fun b hb ↦ ?_
  obtain ⟨hba, hbZ⟩ := mem_erase.mp hb
  -- `Π_b` contains the factor `(X − a)^s`
  have hfac : (fun z ↦ (hermitePi Z s b).eval z * (hermiteT f Z s b).eval (z - b)) =
      fun z ↦ ((∏ c ∈ (Z.erase b).erase a, (X - C c) ^ s).eval z *
        (hermiteT f Z s b).eval (z - b)) * (z - a) ^ s := by
    funext z
    have ha' : a ∈ Z.erase b := mem_erase.mpr ⟨Ne.symm hba, ha⟩
    rw [hermitePi, ← mul_prod_erase _ _ ha', eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    ring
  rw [hfac]
  exact iteratedDeriv_sub_pow_mul_eq_zero
    (((polyCD (∏ c ∈ (Z.erase b).erase a, (X - C c) ^ s)).mul
      (contDiff_eval_sub _ b)).contDiffAt) hm

end Hermite

/-! ### Bounds for the interpolant -/

section Bounds

variable {f : ℂ → ℂ} {Z : Finset ℂ} {s : ℕ}

/-- Near `a` (`|z − a| ≤ ½`), `|G_a(z)| ≤ 2^{s(|Z|−1)}`. -/
lemma norm_hermiteG_le (hsep : Separated Z) {a : ℂ} (ha : a ∈ Z) {z : ℂ}
    (hz : ‖z - a‖ ≤ 1 / 2) : ‖hermiteG Z s a z‖ ≤ 2 ^ (s * (Z.card - 1)) := by
  have hb : ∀ b ∈ Z.erase a, (1 / 2 : ℝ) ^ s ≤ ‖((X - C b) ^ s).eval z‖ := fun b hb ↦ by
    obtain ⟨hba, hbZ⟩ := mem_erase.mp hb
    rw [eval_pow, eval_sub, eval_X, eval_C, norm_pow]
    refine pow_le_pow_left₀ (by norm_num) ?_ _
    have h1 := hsep a ha b hbZ (Ne.symm hba)
    have h2 := norm_sub_le_norm_sub_add_norm_sub a z b
    rw [norm_sub_rev a z] at h2
    linarith
  have hprod : ((1 / 2 : ℝ) ^ s) ^ (Z.erase a).card ≤ ‖(hermitePi Z s a).eval z‖ := by
    rw [hermitePi, eval_prod, norm_prod, ← prod_const]
    exact prod_le_prod₀ (fun _ _ ↦ by positivity) hb
  have hpos : (0 : ℝ) < ((1 / 2 : ℝ) ^ s) ^ (Z.erase a).card := by positivity
  rw [hermiteG, norm_inv]
  calc ‖(hermitePi Z s a).eval z‖⁻¹ ≤ (((1 / 2 : ℝ) ^ s) ^ (Z.erase a).card)⁻¹ :=
        inv_anti₀ hpos hprod
    _ = 2 ^ (s * (Z.card - 1)) := by
        rw [card_erase_of_mem ha, ← pow_mul, one_div, inv_pow, inv_inv]

/-- Cauchy's estimate for `G_a` at `a`: `|G_a^{(j)}(a)| ≤ j! 2^{s(|Z|−1)} 2^j`. -/
lemma norm_iteratedDeriv_hermiteG_le (hsep : Separated Z) {a : ℂ} (ha : a ∈ Z) (j : ℕ) :
    ‖iteratedDeriv j (hermiteG Z s a) a‖ ≤ j.factorial * 2 ^ (s * (Z.card - 1)) * 2 ^ j := by
  have hdiff : DifferentiableOn ℂ (hermiteG Z s a) (closure (ball a (1 / 2))) := by
    rw [closure_ball a (by norm_num)]
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    exact (analyticAt_hermiteG s hsep ha (by linarith)).differentiableAt.differentiableWithinAt
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j
    (by norm_num : (0 : ℝ) < 1 / 2) hdiff.diffContOnCl fun z hz ↦ norm_hermiteG_le hsep ha (by
      rw [mem_sphere, dist_eq_norm] at hz; rw [hz])
  refine h.trans (le_of_eq ?_)
  rw [one_div, inv_pow, div_inv_eq_mul]

/-- The Taylor coefficients of `f · G_a` at `a`: `|[X^n] t_a| ≤ ε 2^{s(|Z|−1)} 4^n` for `n < s`. -/
lemma norm_coeff_hermiteT_le (hf : Differentiable ℂ f) (hsep : Separated Z) {a : ℂ} (ha : a ∈ Z)
    {ε : ℝ} (hε : 0 ≤ ε) (hsmall : ∀ m < s, ‖iteratedDeriv m f a‖ ≤ ε) {n : ℕ} (hn : n < s) :
    ‖iteratedDeriv n (fun z ↦ f z * hermiteG Z s a z) a / n.factorial‖ ≤
      ε * 2 ^ (s * (Z.card - 1)) * 4 ^ n := by
  set Gm : ℝ := 2 ^ (s * (Z.card - 1))
  have hG : AnalyticAt ℂ (hermiteG Z s a) a := analyticAt_hermiteG s hsep ha (by simp)
  rw [iteratedDeriv_fun_mul (hf.analyticAt a).contDiffAt hG.contDiffAt, norm_div,
    Complex.norm_natCast]
  have hn0 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [div_le_iff₀ hn0]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i ∈ range (n + 1), ‖(n.choose i : ℂ) * iteratedDeriv i f a *
      iteratedDeriv (n - i) (hermiteG Z s a) a‖ ≤ ε * Gm * 2 ^ n * n.factorial := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    have h1 := hsmall i (by omega)
    have h2 := norm_iteratedDeriv_hermiteG_le (s := s) hsep ha (n - i)
    have h3 : ((n.choose i : ℕ) : ℝ) * ((n - i).factorial : ℕ) ≤ n.factorial := by
      have := Nat.choose_mul_factorial_mul_factorial hi'
      have h4 : n.choose i * (n - i).factorial ≤ n.factorial := by
        calc n.choose i * (n - i).factorial ≤ n.choose i * i.factorial * (n - i).factorial := by
              gcongr; exact Nat.le_mul_of_pos_right _ i.factorial_pos
          _ = n.factorial := this
      exact_mod_cast h4
    have h5 : (2 : ℝ) ^ (n - i) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (Nat.sub_le n i)
    calc ((n.choose i : ℕ) : ℝ) * ‖iteratedDeriv i f a‖ *
          ‖iteratedDeriv (n - i) (hermiteG Z s a) a‖
        ≤ ((n.choose i : ℕ) : ℝ) * ε * (((n - i).factorial : ℕ) * Gm * 2 ^ (n - i)) := by
          gcongr
      _ = ε * Gm * 2 ^ (n - i) * (((n.choose i : ℕ) : ℝ) * ((n - i).factorial : ℕ)) := by ring
      _ ≤ ε * Gm * 2 ^ n * n.factorial := by gcongr
  calc ∑ i ∈ range (n + 1), _ ≤ ∑ _i ∈ range (n + 1), ε * Gm * 2 ^ n * n.factorial :=
        sum_le_sum hterm
    _ = (n + 1) * (ε * Gm * 2 ^ n * n.factorial) := by simp
    _ ≤ 2 ^ n * (ε * Gm * 2 ^ n * n.factorial) := by
        gcongr
        exact_mod_cast Nat.lt_two_pow_self
    _ = ε * Gm * 4 ^ n * n.factorial := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring

/-- **Size of the interpolant.** If `|f^{(m)}(a)| ≤ ε` for `a ∈ Z`, `m < s`, all points lie in
`|z| ≤ R` and `R ≥ 1`, then `|T(z)| ≤ ε s |Z| (8R)^{s|Z|}` for `|z| ≤ R`. -/
theorem norm_hermite_le (hf : Differentiable ℂ f) (hsep : Separated Z) {ε R : ℝ} (hε : 0 ≤ ε)
    (hR : 1 ≤ R) (hZ : ∀ a ∈ Z, ‖a‖ ≤ R)
    (hsmall : ∀ a ∈ Z, ∀ m < s, ‖iteratedDeriv m f a‖ ≤ ε) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖(hermite f Z s).eval z‖ ≤ ε * (s * Z.card) * (8 * R) ^ (s * Z.card) := by
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hzb : ∀ b ∈ Z, ‖z - b‖ ≤ 2 * R := fun b hb ↦
    (norm_sub_le z b).trans (by linarith [hZ b hb])
  have hterm : ∀ a ∈ Z, ‖(hermitePi Z s a).eval z * (hermiteT f Z s a).eval (z - a)‖ ≤
      ε * s * (8 * R) ^ (s * Z.card) := by
    intro a ha
    set Gm : ℝ := 2 ^ (s * (Z.card - 1)) with hGm
    have hcard : 1 ≤ Z.card := card_pos.mpr ⟨a, ha⟩
    -- `|Π_a(z)| ≤ (2R)^{s(|Z|−1)}`
    have hPi : ‖(hermitePi Z s a).eval z‖ ≤ (2 * R) ^ (s * (Z.card - 1)) := by
      rw [hermitePi, eval_prod, norm_prod]
      calc ∏ b ∈ Z.erase a, ‖((X - C b) ^ s).eval z‖ ≤ ∏ _b ∈ Z.erase a, (2 * R) ^ s :=
            prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun b hb ↦ by
              rw [eval_pow, eval_sub, eval_X, eval_C, norm_pow]
              exact pow_le_pow_left₀ (norm_nonneg _) (hzb b (mem_of_mem_erase hb)) _
        _ = (2 * R) ^ (s * (Z.card - 1)) := by
            rw [prod_const, card_erase_of_mem ha, ← pow_mul]
    -- `|t_a(z − a)| ≤ s ε Gm (8R)^s`
    have ht : ‖(hermiteT f Z s a).eval (z - a)‖ ≤ s * (ε * Gm * (8 * R) ^ s) := by
      rw [hermiteT, taylorPoly, eval_finsetSum]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ range s, ‖(C (iteratedDeriv n (fun z ↦ f z * hermiteG Z s a z) a /
            n.factorial) * X ^ n).eval (z - a)‖
          ≤ ∑ _n ∈ range s, ε * Gm * (8 * R) ^ s := sum_le_sum fun n hn ↦ by
            have hn' := mem_range.mp hn
            rw [eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_pow]
            have h1 := norm_coeff_hermiteT_le hf hsep ha hε (hsmall a ha) hn'
            have h2 : ‖z - a‖ ^ n ≤ (2 * R) ^ n := pow_le_pow_left₀ (norm_nonneg _) (hzb a ha) _
            calc _ ≤ ε * Gm * 4 ^ n * (2 * R) ^ n := by gcongr
              _ = ε * Gm * (8 * R) ^ n := by
                  rw [show (8 : ℝ) * R = 4 * (2 * R) by ring, mul_pow (4 : ℝ) (2 * R)]; ring
              _ ≤ ε * Gm * (8 * R) ^ s :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hn'.le)
                    (mul_nonneg hε (by positivity))
        _ = s * (ε * Gm * (8 * R) ^ s) := by simp
    rw [norm_mul]
    calc ‖(hermitePi Z s a).eval z‖ * ‖(hermiteT f Z s a).eval (z - a)‖
        ≤ (2 * R) ^ (s * (Z.card - 1)) * (s * (ε * Gm * (8 * R) ^ s)) := by gcongr
      _ = ε * s * ((2 * (2 * R)) ^ (s * (Z.card - 1)) * (8 * R) ^ s) := by
          rw [hGm, mul_pow (2 : ℝ) (2 * R)]; ring
      _ ≤ ε * s * ((8 * R) ^ (s * (Z.card - 1)) * (8 * R) ^ s) := by
          have h8 : 2 * (2 * R) ≤ 8 * R := by linarith
          have h := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 2 * (2 * R)) h8 (s * (Z.card - 1))
          have hs0 : 0 ≤ ε * s := mul_nonneg hε (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h (pow_nonneg (by linarith) _)) hs0
      _ = ε * s * (8 * R) ^ (s * Z.card) := by
          rw [← pow_add]; congr 2
          rw [← Nat.mul_succ]; congr 1; omega
  rw [hermite, eval_finsetSum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a ∈ Z, ‖(hermitePi Z s a * (hermiteT f Z s a).comp (X - C a)).eval z‖
      ≤ ∑ _a ∈ Z, ε * s * (8 * R) ^ (s * Z.card) := sum_le_sum fun a ha ↦ by
        simpa [eval_mul, eval_comp] using hterm a ha
    _ = ε * (s * Z.card) * (8 * R) ^ (s * Z.card) := by simp; ring

end Bounds

/-- **The Schwarz lemma with approximate zeros.** Let `f` be entire, `Z` a `1`-separated set of
points in `|z| ≤ ρ`, `3ρ < R`, `R ≥ 1`, `|f| ≤ M` (`M ≥ 1`) on `|z| ≤ R`, and
`|f^{(m)}(a)| ≤ ε` for `a ∈ Z`, `m < s`. With `E = ε s |Z| (8R)^{s|Z|}`, for `|w| ≤ ρ`:
`|f(w)| ≤ (M + E) (2ρ/(R − ρ))^{|Z| s} + E`. -/
theorem norm_le_of_approx_zeros {f : ℂ → ℂ} (hf : Differentiable ℂ f) {Z : Finset ℂ}
    (hsep : Separated Z) {s : ℕ} {ε ρ R M : ℝ} (hε : 0 ≤ ε) (hρ : 0 < ρ) (hρR : 3 * ρ < R)
    (hR : 1 ≤ R) (hM : 1 ≤ M) (hZ : ∀ a ∈ Z, ‖a‖ ≤ ρ)
    (hsmall : ∀ a ∈ Z, ∀ m < s, ‖iteratedDeriv m f a‖ ≤ ε)
    (hbound : ∀ z ∈ closedBall (0 : ℂ) R, ‖f z‖ ≤ M) {w : ℂ} (hw : ‖w‖ ≤ ρ) :
    ‖f w‖ ≤ (M + ε * (s * Z.card) * (8 * R) ^ (s * Z.card)) *
        (2 * ρ / (R - ρ)) ^ (Z.card * s) + ε * (s * Z.card) * (8 * R) ^ (s * Z.card) := by
  set E := ε * (s * Z.card) * (8 * R) ^ (s * Z.card) with hE
  have hE0 : 0 ≤ E := by positivity
  have hZR : ∀ a ∈ Z, ‖a‖ ≤ R := fun a ha ↦ (hZ a ha).trans (by linarith)
  have hT : ∀ z : ℂ, ‖z‖ ≤ R → ‖(hermite f Z s).eval z‖ ≤ E := fun z hz ↦
    norm_hermite_le hf hsep hε hR hZR hsmall hz
  set g : ℂ → ℂ := fun z ↦ f z - (hermite f Z s).eval z
  have hg : Differentiable ℂ g := hf.sub (hermite f Z s).differentiable
  have hgw := norm_le_of_zeros' (f := g) (c := 0) (w := w) hρ hρR (by linarith : 1 ≤ M + E)
    (fun z _ ↦ hg.analyticAt z)
    (fun z hz ↦ by
      have hz' : ‖z‖ ≤ R := by simpa using hz
      exact (norm_sub_le _ _).trans (add_le_add (hbound z hz) (hT z hz')))
    (by simpa using hw) Z (fun a ha ↦ by simpa using hZ a ha) (fun _ ↦ s)
    (fun a ha ↦ natCast_le_analyticOrderAt_of_iteratedDeriv' hg
      fun m hm ↦ iteratedDeriv_sub_hermite_eq_zero s hf hsep ha hm)
  rw [sum_const, smul_eq_mul] at hgw
  have hfw : f w = g w + (hermite f Z s).eval w := by simp [g]
  rw [hfw]
  exact (norm_add_le _ _).trans (add_le_add hgw (hT w (hw.trans (by linarith))))

end Matveev
