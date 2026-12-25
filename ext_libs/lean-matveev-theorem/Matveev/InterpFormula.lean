module

public import Matveev.Lemma161
public import Matveev.ExactInterp
public import Matveev.ApproxSchwarz
public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The interpolation formula (16.1) and its bound

Proves `Matveev.interp_bound` (formerly a cited 📌 `sorry` in `Matveev/Cited/Interpolation.lean`).

* `circle_eq_sum`: a residue theorem for `F/W`, `F` entire and `W` a product of factors `ζ − a_i`.
  The integral over the big circle is the sum of the integrals over small circles around the
  `a_i`. Induction on the number of factors: `F = F(a) + (ζ − a)·dslope F a` removes a factor and
  leaves `1/W`; two different factors split by partial fractions; `(ζ − a)^{−n}` is in Mathlib.
* `exists_taylor`: `f = Σ_{τ<n} f^{(τ)}(a)/τ! (ζ − a)^τ + (ζ − a)^n g` with `g` entire.
* `interp_bound'`: apply `circle_eq_sum` to `f/((ζ − z)Q)` and estimate.
-/

@[expose] public section

open Finset Metric Complex

namespace Matveev

namespace InterpFormula

section Residue

variable {ι : Type*} [Fintype ι]

/-- `∏_{i ∈ l} (ζ − a_i)`, with repetitions. -/
noncomputable def W (a : ι → ℂ) (l : List ι) (ζ : ℂ) : ℂ := (l.map fun i ↦ ζ - a i).prod

omit [Fintype ι] in
lemma W_cons (a : ι → ℂ) (i : ι) (l : List ι) (ζ : ℂ) :
    W a (i :: l) ζ = (ζ - a i) * W a l ζ := by simp [W]

omit [Fintype ι] in
lemma W_perm (a : ι → ℂ) {l l' : List ι} (h : l.Perm l') (ζ : ℂ) : W a l ζ = W a l' ζ :=
  (h.map _).prod_eq

omit [Fintype ι] in
lemma W_ne_zero (a : ι → ℂ) (l : List ι) {ζ : ℂ} (h : ∀ i, ζ ≠ a i) : W a l ζ ≠ 0 := by
  unfold W
  refine List.prod_ne_zero fun h0 ↦ ?_
  obtain ⟨i, -, hi⟩ := List.mem_map.mp h0
  exact h i (sub_eq_zero.mp hi)

omit [Fintype ι] in
lemma differentiable_W (a : ι → ℂ) (l : List ι) : Differentiable ℂ (W a l) := by
  induction l with
  | nil =>
    rw [show W a [] = fun _ ↦ (1 : ℂ) from funext fun ζ ↦ by simp [W]]
    exact differentiable_const _
  | cons i l ih =>
    rw [show W a (i :: l) = fun ζ ↦ (ζ - a i) * W a l ζ from funext fun ζ ↦ W_cons a i l ζ]
    exact (differentiable_id.sub_const _).mul ih

/-- **Residue theorem for `F/W`.** -/
theorem circle_eq_sum (a : ι → ℂ) {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (ha : ∀ i, a i ∈ ball (0 : ℂ) R) (hsep : ∀ i j, i ≠ j → a j ∉ closedBall (a i) r)
    (l : List ι) {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    (∮ ζ in C(0, R), F ζ / W a l ζ) = ∑ i, ∮ ζ in C(a i, r), F ζ / W a l ζ := by
  classical
  have hb : ∀ ζ ∈ sphere (0 : ℂ) R, ∀ i, ζ ≠ a i := fun ζ hζ i h ↦ by
    have := ha i
    rw [← h, mem_ball, mem_sphere.mp hζ] at this
    exact lt_irrefl _ this
  have hs : ∀ j, ∀ ζ ∈ sphere (a j) r, ∀ i, ζ ≠ a i := fun j ζ hζ i h ↦ by
    by_cases hij : j = i
    · subst hij
      rw [h, mem_sphere, dist_self] at hζ
      exact hr.ne hζ
    · exact hsep j i hij (h ▸ sphere_subset_closedBall hζ)
  have hintg : ∀ (l : List ι) (G : ℂ → ℂ), Differentiable ℂ G →
      CircleIntegrable (fun ζ ↦ G ζ / W a l ζ) 0 R ∧
      ∀ j, CircleIntegrable (fun ζ ↦ G ζ / W a l ζ) (a j) r := fun l G hG ↦
    ⟨(hG.continuous.continuousOn.div (differentiable_W a l).continuous.continuousOn
        fun ζ hζ ↦ W_ne_zero a l (hb ζ hζ)).circleIntegrable hR.le,
      fun j ↦ (hG.continuous.continuousOn.div (differentiable_W a l).continuous.continuousOn
        fun ζ hζ ↦ W_ne_zero a l (hs j ζ hζ)).circleIntegrable hr.le⟩
  -- linearity
  have hadd : ∀ (l l₁ l₂ : List ι) (G G₁ G₂ : ℂ → ℂ), Differentiable ℂ G₁ → Differentiable ℂ G₂ →
      (∀ ζ, (∀ i, ζ ≠ a i) → G ζ / W a l ζ = G₁ ζ / W a l₁ ζ + G₂ ζ / W a l₂ ζ) →
      ((∮ ζ in C(0, R), G₁ ζ / W a l₁ ζ) = ∑ i, ∮ ζ in C(a i, r), G₁ ζ / W a l₁ ζ) →
      ((∮ ζ in C(0, R), G₂ ζ / W a l₂ ζ) = ∑ i, ∮ ζ in C(a i, r), G₂ ζ / W a l₂ ζ) →
      (∮ ζ in C(0, R), G ζ / W a l ζ) = ∑ i, ∮ ζ in C(a i, r), G ζ / W a l ζ := by
    intro l l₁ l₂ G G₁ G₂ h₁ h₂ heq hI₁ hI₂
    rw [circleIntegral.integral_congr hR.le fun ζ hζ ↦ heq ζ (hb ζ hζ),
      circleIntegral.integral_add (hintg l₁ G₁ h₁).1 (hintg l₂ G₂ h₂).1, hI₁, hI₂,
      ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [circleIntegral.integral_congr hr.le fun ζ hζ ↦ heq ζ (hs i ζ hζ),
      circleIntegral.integral_add ((hintg l₁ G₁ h₁).2 i) ((hintg l₂ G₂ h₂).2 i)]
  induction hN : l.length generalizing l F with
  | zero =>
    rw [List.length_eq_zero_iff] at hN
    subst hN
    simp only [W, List.map_nil, List.prod_nil, div_one]
    rw [hF.diffContOnCl.circleIntegral_eq_zero hR.le,
      sum_eq_zero fun i _ ↦ hF.diffContOnCl.circleIntegral_eq_zero hr.le]
  | succ N ih =>
    obtain ⟨i, t, rfl⟩ := List.exists_cons_of_length_eq_add_one hN
    have ht : t.length = N := by simpa using hN
    -- constants over `W`
    have hconst : ∀ c : ℂ, (∮ ζ in C(0, R), c / W a (i :: t) ζ) =
        ∑ j, ∮ ζ in C(a j, r), c / W a (i :: t) ζ := by
      intro c
      by_cases hall : ∀ j ∈ t, j = i
      · -- `W = (ζ − a_i)^{N+1}`
        have hW : ∀ ζ, c / W a (i :: t) ζ = c * (ζ - a i) ^ (-((N : ℤ) + 1)) := fun ζ ↦ by
          rw [List.eq_replicate_of_mem hall, ht, W_cons, W, List.map_replicate,
            List.prod_replicate, ← pow_succ', div_eq_mul_inv, zpow_neg]
          norm_cast
        simp only [hW, circleIntegral.integral_const_mul]
        rw [← mul_sum]
        congr 1
        rcases Nat.eq_zero_or_pos N with h0 | hpos
        · subst h0
          simp only [Nat.cast_zero, zero_add, zpow_neg_one]
          rw [circleIntegral.integral_sub_inv_of_mem_ball (ha i), sum_eq_single i]
          · rw [circleIntegral.integral_sub_center_inv _ hr.ne']
          · intro j _ hj
            refine DiffContOnCl.circleIntegral_eq_zero hr.le
              (DifferentiableOn.diffContOnCl fun ζ hζ ↦ ?_)
            refine ((differentiableAt_id.sub_const _).inv ?_).differentiableWithinAt
            rw [closure_ball _ hr.ne'] at hζ
            exact sub_ne_zero.mpr fun h ↦ hsep j i hj (h ▸ hζ)
          · exact fun h ↦ absurd (mem_univ i) h
        · have hne : -((N : ℤ) + 1) ≠ -1 := by omega
          rw [circleIntegral.integral_sub_zpow_of_ne hne,
            sum_eq_zero fun j _ ↦ circleIntegral.integral_sub_zpow_of_ne hne _ _ _]
      · -- two different factors
        push Not at hall
        obtain ⟨j, hj, hji⟩ := hall
        have hperm : t.Perm (j :: t.erase j) := List.perm_cons_erase hj
        have hlen : (t.erase j).length + 1 = N := by
          rw [← ht, hperm.length_eq, List.length_cons]
        have haij : a i - a j ≠ 0 := sub_ne_zero.mpr fun h ↦
          hsep j i hji (by rw [h]; exact mem_closedBall_self hr.le)
        refine hadd _ (i :: t.erase j) (j :: t.erase j) (fun _ ↦ c) (fun _ ↦ c / (a i - a j))
          (fun _ ↦ -(c / (a i - a j))) (differentiable_const _) (differentiable_const _) ?_
          (ih _ (differentiable_const _) (by simpa using hlen))
          (ih _ (differentiable_const _) (by simpa using hlen))
        intro ζ hζ
        have e1 : ζ - a i ≠ 0 := sub_ne_zero.mpr (hζ i)
        have e2 : ζ - a j ≠ 0 := sub_ne_zero.mpr (hζ j)
        have e3 := W_ne_zero a (t.erase j) hζ
        rw [W_cons, W_perm a hperm, W_cons, W_cons]
        field_simp
        ring
    -- remove one factor
    have hd : Differentiable ℂ (dslope F (a i)) := by
      rw [← differentiableOn_univ] at hF ⊢
      exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hF
    refine hadd _ (i :: t) t F (fun _ ↦ F (a i)) (dslope F (a i)) (differentiable_const _) hd ?_
      (hconst _) (ih t hd ht)
    intro ζ hζ
    have e1 : ζ - a i ≠ 0 := sub_ne_zero.mpr (hζ i)
    have e3 := W_ne_zero a t hζ
    have h := sub_smul_dslope F (a i) ζ
    rw [smul_eq_mul] at h
    rw [W_cons, show F ζ = F (a i) + (ζ - a i) * dslope F (a i) ζ by rw [h]; ring]
    field_simp

end Residue

/-- Taylor's formula with entire remainder. -/
lemma exists_taylor {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : ℂ) (n : ℕ) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ ζ, f ζ =
      (∑ τ ∈ range n, iteratedDeriv τ f a / τ.factorial * (ζ - a) ^ τ) + (ζ - a) ^ n * g ζ := by
  have hd : Differentiable ℂ fun ζ ↦ f ζ - (taylorPoly f a n).eval (ζ - a) :=
    hf.sub ((taylorPoly f a n).differentiable.comp (differentiable_id.sub_const a))
  obtain ⟨g, hg, h⟩ := exists_eq_pow_mul hd (a := a) (n := n)
    (natCast_le_analyticOrderAt_of_iteratedDeriv' hd fun k hk ↦
      iteratedDeriv_sub_taylorPoly_eq_zero (hf.analyticAt a) hk)
  refine ⟨g, hg, fun ζ ↦ ?_⟩
  have e : (taylorPoly f a n).eval (ζ - a) =
      ∑ τ ∈ range n, iteratedDeriv τ f a / τ.factorial * (ζ - a) ^ τ := by
    simp [taylorPoly, Polynomial.eval_finsetSum]
  rw [← h ζ, e]
  ring

/-- **The bound from the interpolation formula (16.1).** -/
theorem interp_bound' {f : ℂ → ℂ} (hf : Differentiable ℂ f) (X T : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {z : ℂ} {r R B₁ B₂ : ℝ} (hr : 0 < r) (hrδ : r ≤ δ / 2) (hzR : ‖z‖ < R)
    (hdisc : ∀ k < X, |apPt X δ k| + r < R) (hz : ∀ k < X, 2 * r ≤ ‖z - (apPt X δ k : ℂ)‖)
    (hB₁ : ∀ ζ : ℂ, ‖ζ‖ = R →
      ‖apPc X δ z ^ (T + 1)‖ * ‖f ζ‖ ≤ B₁ * ‖apPc X δ ζ ^ (T + 1)‖)
    (hB₂ : ∀ k < X, ∀ ξ : ℂ, ‖ξ - (apPt X δ k : ℂ)‖ = r →
      ‖apPc X δ z ^ (T + 1)‖ ≤ B₂ * ‖apPc X δ ξ ^ (T + 1)‖) :
    ‖f z‖ ≤ R / (R - ‖z‖) * B₁ +
      ∑ k ∈ range X, ∑ τ ∈ range (T + 1),
        ‖iteratedDeriv τ f (apPt X δ k : ℂ)‖ / τ.factorial * r ^ τ * B₂ := by
  classical
  have hR : 0 < R := (norm_nonneg z).trans_lt hzR
  set x : ℕ → ℂ := fun k ↦ (apPt X δ k : ℂ) with hx
  set Q : ℂ → ℂ := fun ζ ↦ apPc X δ ζ ^ (T + 1) with hQdef
  -- the nodes `z, x_0, …, x_{X−1}`
  set a : Option (Fin X) → ℂ := fun o ↦ o.elim z fun k ↦ x k with ha
  have hxsep : ∀ j k : ℕ, j ≠ k → r < ‖x k - x j‖ := by
    intro j k hjk
    have h1 : x k - x j = ((((k : ℝ) - j) * δ : ℝ) : ℂ) := by
      simp only [hx, apPt]; push_cast; ring
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hδ]
    have h2 : (1 : ℝ) ≤ |(k : ℝ) - j| := by
      have : (1 : ℤ) ≤ |(k : ℤ) - j| := Int.one_le_abs (by omega)
      exact_mod_cast this
    nlinarith
  have haball : ∀ i, a i ∈ ball (0 : ℂ) R := by
    rintro (_ | k)
    · exact mem_ball_zero_iff.mpr hzR
    · refine mem_ball_zero_iff.mpr ?_
      change ‖((apPt X δ k : ℝ) : ℂ)‖ < R
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith [hdisc k k.2]
  have hsep : ∀ i j, i ≠ j → a j ∉ closedBall (a i) r := by
    rintro (_ | i) (_ | j) hij h <;> rw [mem_closedBall, dist_eq_norm] at h
    · exact hij rfl
    · have h1 := hz j j.2
      rw [← norm_sub_rev] at h1
      change ‖x j - z‖ ≤ r at h
      change 2 * r ≤ ‖x j - z‖ at h1
      linarith
    · have h1 := hz i i.2
      change ‖z - x i‖ ≤ r at h
      change 2 * r ≤ ‖z - x i‖ at h1
      linarith
    · have h1 := hxsep i j fun h' ↦ hij (congrArg some (Fin.ext h'))
      change ‖x j - x i‖ ≤ r at h
      linarith
  set l : List (Option (Fin X)) :=
    none :: (List.replicate (T + 1) ((List.finRange X).map some)).flatten with hl
  have hWl : ∀ ζ, W a l ζ = (ζ - z) * Q ζ := by
    intro ζ
    rw [hl, W_cons]
    congr 1
    simp only [W, List.map_flatten, List.prod_flatten, List.map_replicate, List.prod_replicate,
      List.map_map]
    rw [hQdef]
    congr 1
    rw [apPc, Finset.prod_range, Fin.prod_univ_def]
    rfl
  have hQ0 : ∀ ζ, (∀ k < X, ζ ≠ x k) → Q ζ ≠ 0 := fun ζ h ↦
    pow_ne_zero _ (prod_ne_zero_iff.mpr fun k hk ↦ sub_ne_zero.mpr (h k (mem_range.mp hk)))
  have hPd : Differentiable ℂ (apPc X δ) := by
    unfold apPc
    exact Differentiable.fun_finsetProd fun k _ ↦ differentiable_id.sub_const _
  have hQd : Differentiable ℂ Q := hPd.pow _
  have hzx : ∀ k < X, z ≠ x k := fun k hk h ↦ by
    have := hz k hk
    rw [show z = (apPt X δ k : ℂ) from h, sub_self, norm_zero] at this
    linarith
  have hq : 0 < ‖Q z‖ := norm_pos_iff.mpr (hQ0 z hzx)
  have key := circle_eq_sum a hR hr haball hsep l hf
  simp only [hWl] at key
  rw [Fintype.sum_option] at key
  -- the pole at `z`
  have hzint : (∮ ζ in C(a none, r), f ζ / ((ζ - z) * Q ζ)) = 2 * Real.pi * I * (f z / Q z) := by
    have hd : DifferentiableOn ℂ (fun ζ ↦ f ζ / Q ζ) (closedBall z r) := fun ζ hζ ↦ by
      refine ((hf ζ).div (hQd ζ) (hQ0 ζ fun k hk h ↦ ?_)).differentiableWithinAt
      have h1 := hz k hk
      rw [mem_closedBall, dist_eq_norm, h, norm_sub_rev] at hζ
      change 2 * r ≤ ‖z - x k‖ at h1
      linarith
    have h := hd.circleIntegral_sub_inv_smul (mem_ball_self hr)
    simp only [smul_eq_mul] at h
    rw [← h]
    refine circleIntegral.integral_congr hr.le fun ζ _ ↦ ?_
    rw [div_mul_eq_div_div, div_right_comm, div_eq_inv_mul]
  -- the big circle
  have hbig : ‖∮ ζ in C(0, R), f ζ / ((ζ - z) * Q ζ)‖ ≤
      2 * Real.pi * R * (B₁ / ((R - ‖z‖) * ‖Q z‖)) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hR.le fun ζ hζ ↦ ?_
    have hζR : ‖ζ‖ = R := mem_sphere_zero_iff_norm.mp hζ
    have hQζ : 0 < ‖Q ζ‖ := norm_pos_iff.mpr (hQ0 ζ fun k hk h ↦ by
      have h1 := hdisc k hk
      rw [h] at hζR
      change ‖((apPt X δ k : ℝ) : ℂ)‖ = R at hζR
      rw [Complex.norm_real, Real.norm_eq_abs] at hζR
      linarith)
    have h1 : R - ‖z‖ ≤ ‖ζ - z‖ := hζR ▸ norm_sub_norm_le ζ z
    have h0 : 0 < R - ‖z‖ := by linarith
    have h2 : ‖Q z‖ * ‖f ζ‖ ≤ B₁ * ‖Q ζ‖ := hB₁ ζ hζR
    rw [norm_div, norm_mul]
    calc ‖f ζ‖ / (‖ζ - z‖ * ‖Q ζ‖) ≤ ‖f ζ‖ / ((R - ‖z‖) * ‖Q ζ‖) := by gcongr
      _ ≤ B₁ / ((R - ‖z‖) * ‖Q z‖) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
  -- the small circles
  have hsmall : ∀ k : Fin X, ‖∮ ζ in C(a (some k), r), f ζ / ((ζ - z) * Q ζ)‖ ≤
      2 * Real.pi * ((∑ τ ∈ range (T + 1),
        ‖iteratedDeriv τ f (x k)‖ / τ.factorial * r ^ τ) * B₂ / ‖Q z‖) := by
    intro k
    change ‖∮ ζ in C(x k, r), f ζ / ((ζ - z) * Q ζ)‖ ≤ _
    obtain ⟨g, hg, hfg⟩ := exists_taylor hf (x k) (T + 1)
    set p : ℂ → ℂ := fun ζ ↦
      ∑ τ ∈ range (T + 1), iteratedDeriv τ f (x k) / τ.factorial * (ζ - x k) ^ τ with hp
    set P' : ℂ → ℂ := fun ζ ↦ ∏ j ∈ (range X).erase k, (ζ - x j) with hP'
    have hP'd : Differentiable ℂ P' :=
      Differentiable.fun_finsetProd fun j _ ↦ differentiable_id.sub_const _
    have hQP : ∀ ζ, Q ζ = (ζ - x k) ^ (T + 1) * P' ζ ^ (T + 1) := fun ζ ↦ by
      rw [← mul_pow]
      change apPc X δ ζ ^ (T + 1) = ((ζ - x k) * ∏ j ∈ (range X).erase k, (ζ - x j)) ^ (T + 1)
      rw [mul_prod_erase (range X) (fun j ↦ ζ - x j) (mem_range.mpr k.2)]
      rfl
    have hzin : ∀ ζ ∈ closedBall (x k) r, r ≤ ‖ζ - z‖ := fun ζ hζ ↦ by
      rw [mem_closedBall, dist_eq_norm] at hζ
      have h1 : 2 * r ≤ ‖z - x k‖ := hz k k.2
      have h2 : ‖z - x k‖ ≤ ‖ζ - z‖ + ‖ζ - x k‖ := by
        rw [norm_sub_rev ζ z]
        exact norm_sub_le_norm_sub_add_norm_sub z ζ (x k)
      linarith
    have hP'0 : ∀ ζ ∈ closedBall (x k) r, P' ζ ≠ 0 := fun ζ hζ ↦
      prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr fun h ↦ by
        have h1 := hxsep k j (mem_erase.mp hj).1.symm
        rw [mem_closedBall, dist_eq_norm, h] at hζ
        linarith
    have hne : ∀ ζ ∈ sphere (x k) r, ζ - x k ≠ 0 := fun ζ hζ h ↦ by
      rw [mem_sphere, dist_eq_norm, h, norm_zero] at hζ
      exact hr.ne hζ
    have hz0 : ∀ ζ ∈ closedBall (x k) r, ζ - z ≠ 0 := fun ζ hζ ↦
      norm_pos_iff.mp (hr.trans_le (hzin ζ hζ))
    have hQs : ∀ ζ ∈ sphere (x k) r, Q ζ ≠ 0 := fun ζ hζ ↦ by
      rw [hQP]
      exact mul_ne_zero (pow_ne_zero _ (hne ζ hζ))
        (pow_ne_zero _ (hP'0 ζ (sphere_subset_closedBall hζ)))
    have hpd : Differentiable ℂ p := Differentiable.fun_sum fun τ _ ↦
      ((differentiable_id.sub_const _).pow _).const_mul _
    -- the remainder contributes nothing
    have hrem : DifferentiableOn ℂ (fun ζ ↦ g ζ / ((ζ - z) * P' ζ ^ (T + 1)))
        (closedBall (x k) r) := fun ζ hζ ↦
      ((hg ζ).div ((differentiableAt_id.sub_const z).mul ((hP'd ζ).pow _))
        (mul_ne_zero (hz0 ζ hζ) (pow_ne_zero _ (hP'0 ζ hζ)))).differentiableWithinAt
    have hsplit : (∮ ζ in C(x k, r), f ζ / ((ζ - z) * Q ζ)) =
        ∮ ζ in C(x k, r), p ζ / ((ζ - z) * Q ζ) := by
      have h0 : (∮ ζ in C(x k, r), g ζ / ((ζ - z) * P' ζ ^ (T + 1))) = 0 :=
        (hrem.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hr.le
      have h1 : CircleIntegrable (fun ζ ↦ p ζ / ((ζ - z) * Q ζ)) (x k) r :=
        (hpd.continuous.continuousOn.div
          ((differentiable_id.sub_const z).mul hQd).continuous.continuousOn fun ζ hζ ↦
            mul_ne_zero (hz0 ζ (sphere_subset_closedBall hζ)) (hQs ζ hζ)).circleIntegrable hr.le
      have h2 : CircleIntegrable (fun ζ ↦ g ζ / ((ζ - z) * P' ζ ^ (T + 1))) (x k) r :=
        (hrem.continuousOn.mono sphere_subset_closedBall).circleIntegrable hr.le
      rw [← add_zero (∮ ζ in C(x k, r), p ζ / ((ζ - z) * Q ζ)), ← h0,
        ← circleIntegral.integral_add h1 h2]
      refine circleIntegral.integral_congr hr.le fun ζ hζ ↦ ?_
      have e1 := hz0 ζ (sphere_subset_closedBall hζ)
      have e2 := pow_ne_zero (T + 1) (hne ζ hζ)
      have e3 := pow_ne_zero (T + 1) (hP'0 ζ (sphere_subset_closedBall hζ))
      change f ζ / ((ζ - z) * Q ζ) = p ζ / ((ζ - z) * Q ζ) + g ζ / ((ζ - z) * P' ζ ^ (T + 1))
      rw [hfg ζ, hQP, add_div]
      congr 1
      field_simp
    rw [hsplit]
    set S := ∑ τ ∈ range (T + 1), ‖iteratedDeriv τ f (x k)‖ / τ.factorial * r ^ τ with hS
    have hS0 : 0 ≤ S := sum_nonneg fun τ _ ↦ by positivity
    refine (circleIntegral.norm_integral_le_of_norm_le_const (C := S * B₂ / (r * ‖Q z‖)) hr.le
      fun ζ hζ ↦ ?_).trans (le_of_eq (by field_simp))
    have hζr : ‖ζ - x k‖ = r := by rw [← dist_eq_norm]; exact mem_sphere.mp hζ
    have hpS : ‖p ζ‖ ≤ S := (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun τ _ ↦ by
      rw [norm_mul, norm_div, norm_pow, hζr, Complex.norm_natCast]))
    have h1 := hzin ζ (sphere_subset_closedBall hζ)
    have hQζ : 0 < ‖Q ζ‖ := norm_pos_iff.mpr (hQs ζ hζ)
    have h2 : ‖Q z‖ ≤ B₂ * ‖Q ζ‖ := hB₂ k k.2 ζ hζr
    rw [norm_div, norm_mul]
    calc ‖p ζ‖ / (‖ζ - z‖ * ‖Q ζ‖) ≤ S / (r * ‖Q ζ‖) := by gcongr
      _ ≤ S * B₂ / (r * ‖Q z‖) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hS0 hr.le)
        nlinarith
  -- conclusion
  rw [hzint] at key
  have hfz : 2 * Real.pi * (‖f z‖ / ‖Q z‖) ≤ 2 * Real.pi * R * (B₁ / ((R - ‖z‖) * ‖Q z‖)) +
      ∑ k : Fin X, 2 * Real.pi * ((∑ τ ∈ range (T + 1),
        ‖iteratedDeriv τ f (x k)‖ / τ.factorial * r ^ τ) * B₂ / ‖Q z‖) := by
    have e : 2 * Real.pi * (‖f z‖ / ‖Q z‖) = ‖2 * Real.pi * I * (f z / Q z)‖ := by
      rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      simp
    rw [e, eq_sub_of_add_eq key.symm]
    exact (norm_sub_le _ _).trans (add_le_add hbig
      ((norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ hsmall k)))
  have h0 : 0 < R - ‖z‖ := by linarith
  rw [← mul_sum, mul_assoc (2 * Real.pi), ← mul_add, mul_le_mul_iff_right₀ (by positivity),
    div_le_iff₀ hq, add_mul, sum_mul] at hfz
  refine hfz.trans (le_of_eq ?_)
  rw [Finset.sum_range]
  congr 1
  · field_simp
  · refine sum_congr rfl fun k _ ↦ ?_
    rw [div_mul_cancel₀ _ hq.ne', sum_mul]

end InterpFormula

end Matveev
