import SLC.Concise.PeriodMatrices
import SLC.Concise.SpectralJordan

/-!
# Spectral support bridge and rational invariant subspaces for Lemma 73

This module bridges complex generalized-eigenspace Jordan expansions (`SLC.Spectral`)
to the real upper spectral support predicate (`SLC.PeriodShift.Supported`) and the
matrix feasibility setup (`SLC.PeriodShift.Matrices`). It also establishes that
real scalar extensions of rational kernel bases satisfy all extended linear
constraints and inherit update invariance.
-/

noncomputable section

namespace SLC.PeriodShift

open Finset RegularSigns

private theorem choose_upper (t k : ℕ) : (t.choose k : ℝ) ≤ (t : ℝ) ^ k := by
  have h : t.choose k ≤ t ^ k := calc
    _ ≤ k.factorial * t.choose k := Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
    _ = t.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose t k).symm
    _ ≤ _ := Nat.descFactorial_le_pow _ _
  exact_mod_cast h

theorem Supported.smul {r : ℝ} (hr : 0 < r) {k : ℕ} (a : ℝ) {f : ℕ → ℝ}
    (hf : Supported r k f) : Supported r k (fun t => a * f t) := by
  induction hf with
  | @lower f h =>
    refine .lower (fun ε hε => ?_)
    have hε' : 0 < ε / (|a| + 1) := div_pos hε (by positivity)
    obtain ⟨N, hN⟩ := h (ε / (|a| + 1)) hε'
    refine ⟨N, fun t ht => ?_⟩
    rw [abs_mul]
    calc
      |a| * |f t| ≤ |a| * (ε / (|a| + 1) * monomial r k t) :=
        mul_le_mul_of_nonneg_left (hN t ht) (abs_nonneg a)
      _ ≤ (|a| + 1) * (ε / (|a| + 1) * monomial r k t) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (mul_nonneg hε'.le (monomial_nonneg hr k t))
      _ = ε * monomial r k t := by
        rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)]
  | @same c C hc =>
    have eq : (fun t => a * wave r k c t) = wave r k (fun t => a * c t) := by
      funext t
      simp only [wave]
      ring
    rw [eq]
    refine .same (|a| * C) (fun t => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hc t) (abs_nonneg a)
  | @add f g _ _ ihf ihg =>
    simpa only [mul_add] using Supported.add ihf ihg

theorem Supported.congr_tail {r : ℝ} (hr : 1 < r) {k N₀ : ℕ} {f g : ℕ → ℝ}
    (hfg : ∀ t ≥ N₀, f t = g t) (hg : Supported r k g) : Supported r k f := by
  have hdiff : Supported r k (fun t => f t - g t) :=
    Supported.polynomial hr k (C := 0) 0 N₀ (fun t ht => by simp [hfg t ht])
  have heq : f = fun t => (f t - g t) + g t := by
    funext t
    ring
  rw [heq]
  exact Supported.add hdiff hg

/-- A single complex Jordan term whose `(‖u‖, d)` does not exceed `(r, k)` has
real part supported below `(r, k)`. -/
theorem supported_of_jordanTerm {r : ℝ} (hr : 1 < r) (k : ℕ) {u : ℂ} {d : ℕ} {b : ℂ}
    (hord : ‖u‖ < r ∨ (‖u‖ = r ∧ d ≤ k)) :
    Supported r k (fun t => (SLC.Spectral.jordanTerm u d b t).re) := by
  have hrpos : 0 < r := zero_lt_one.trans hr
  by_cases hu0 : u = 0
  · subst hu0
    refine Supported.polynomial hr k (C := 0) 0 (d + 1) (fun t ht => ?_)
    have hpos : 0 < t - d := Nat.sub_pos_of_lt ht
    simp [SLC.Spectral.jordanTerm, zero_pow hpos.ne']
  have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  by_cases htop : ‖u‖ = r ∧ d = k
  · obtain ⟨hur, rfl⟩ := htop
    let c : ℕ → ℝ := fun t => if t < d then 0 else ((b / u ^ d) * (u / (r : ℂ)) ^ t).re
    have heq : (fun t => (SLC.Spectral.jordanTerm u d b t).re) = wave r d c := by
      funext t
      by_cases ht : t < d
      · simp [SLC.Spectral.jordanTerm, Nat.choose_eq_zero_of_lt ht, wave, c, ht]
      · have hdt : d ≤ t := Nat.le_of_not_gt ht
        have hnorm := SLC.Spectral.normalized_top hrpos hur b hdt
        have hmul : SLC.Spectral.jordanTerm u d b t =
            (SLC.Spectral.scale r d t : ℂ) * (b / u ^ d * (u / (r : ℂ)) ^ t) := by
          have hs : (SLC.Spectral.scale r d t : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (SLC.Spectral.scale_pos hrpos hdt).ne'
          exact ((div_eq_iff hs).mp hnorm).trans (mul_comm _ _)
        rw [hmul, Complex.re_ofReal_mul]
        simp only [SLC.Spectral.scale, wave, c, ht, ↓reduceIte]
    rw [heq]
    refine .same (‖b‖ / r ^ d) (fun t => ?_)
    by_cases ht : t < d
    · simp only [c, ht, ↓reduceIte, abs_zero]
      exact div_nonneg (norm_nonneg b) (pow_nonneg hrpos.le d)
    · simp only [c, ht, ↓reduceIte]
      calc
        |((b / u ^ d) * (u / (r : ℂ)) ^ t).re|
            ≤ ‖(b / u ^ d) * (u / (r : ℂ)) ^ t‖ := Complex.abs_re_le_norm _
        _ = (‖b‖ / ‖u‖ ^ d) * (‖u‖ / r) ^ t := by
            rw [norm_mul, norm_div, norm_pow, norm_pow, norm_div,
              Complex.norm_real, Real.norm_of_nonneg hrpos.le]
        _ = ‖b‖ / r ^ d := by
            rw [hur, div_self hrpos.ne', one_pow, mul_one]
  · have hear : Earlier ‖u‖ d r k := by
      rcases hord with hlt | ⟨heq, hle⟩
      · exact .inl hlt
      · exact .inr ⟨heq, lt_of_le_of_ne hle (fun h => htop ⟨heq, h⟩)⟩
    refine .lower (Minor.of_bound hupos hear (‖b‖ * (‖u‖⁻¹) ^ d) d (fun t ht => ?_))
    have hp : ‖u‖ ^ (t - d) = ‖u‖ ^ t * (‖u‖⁻¹) ^ d := by
      have h1 : ‖u‖ ^ t = ‖u‖ ^ (t - d) * ‖u‖ ^ d := by
        rw [← pow_add, Nat.sub_add_cancel ht]
      rw [h1, mul_assoc, ← mul_pow, mul_inv_cancel₀ hupos.ne', one_pow, mul_one]
    calc
      |(SLC.Spectral.jordanTerm u d b t).re|
          ≤ ‖SLC.Spectral.jordanTerm u d b t‖ := Complex.abs_re_le_norm _
      _ = (t.choose d : ℝ) * ‖u‖ ^ (t - d) * ‖b‖ := by
          rw [SLC.Spectral.jordanTerm, norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      _ ≤ (t : ℝ) ^ d * (‖u‖ ^ t * (‖u‖⁻¹) ^ d) * ‖b‖ := by
          rw [hp]
          gcongr
          exact choose_upper t d
      _ = ‖b‖ * (‖u‖⁻¹) ^ d * monomial ‖u‖ d t := by
          rw [monomial]
          ring

/-- A real sequence equal on a tail to a polynomially bounded remainder plus a
complex Jordan expansion of `MaxOrder` at most `(r, k)` is `Supported r k`. -/
theorem supported_of_expansion {r : ℝ} (hr : 1 < r) (k : ℕ)
    {s : Finset ℂ} {D : ℕ} {c : ℂ → ℕ → ℂ} {e f : ℕ → ℝ}
    {C : ℝ} {m N₀ : ℕ}
    (hexp : ∀ t ≥ N₀, f t = e t +
      (∑ u ∈ s, ∑ d ∈ range (D + 1), SLC.Spectral.jordanTerm u d (c u d) t).re)
    (he : ∀ t ≥ N₀, |e t| ≤ C * (t : ℝ) ^ m)
    (hmax : SLC.Spectral.MaxOrder s (D + 1) c r k) :
    Supported r k f := by
  have hrpos : 0 < r := zero_lt_one.trans hr
  have hsum : Supported r k (fun t =>
      (∑ u ∈ s, ∑ d ∈ range (D + 1), SLC.Spectral.jordanTerm u d (c u d) t).re) := by
    simp only [Complex.re_sum]
    refine Supported.sum hrpos s _ (fun u hu => Supported.sum hrpos (range (D + 1)) _ (fun d hd => ?_))
    by_cases hc : c u d = 0
    · have hz : (fun t => (SLC.Spectral.jordanTerm u d (c u d) t).re) = fun _ => 0 := by
        funext t
        simp [SLC.Spectral.jordanTerm, hc]
      rw [hz]
      exact .lower (Minor.zero hrpos k)
    · exact supported_of_jordanTerm hr k (hmax u hu d (mem_range.mp hd) hc)
  exact Supported.congr_tail hr hexp (Supported.add (Supported.polynomial hr k m N₀ he) hsum)

/-- Complex-remainder variant of `supported_of_expansion`. -/
theorem supported_of_complex_expansion {r : ℝ} (hr : 1 < r) (k : ℕ)
    {s : Finset ℂ} {D : ℕ} {c : ℂ → ℕ → ℂ} {e : ℕ → ℂ} {f : ℕ → ℝ}
    {C : ℝ} {m N₀ : ℕ}
    (hexp : ∀ t ≥ N₀, (f t : ℂ) = e t +
      ∑ u ∈ s, ∑ d ∈ range (D + 1), SLC.Spectral.jordanTerm u d (c u d) t)
    (he : ∀ t ≥ N₀, ‖e t‖ ≤ C * (t : ℝ) ^ m)
    (hmax : SLC.Spectral.MaxOrder s (D + 1) c r k) :
    Supported r k f :=
  supported_of_expansion hr k (e := fun t => (e t).re) (C := C) (m := m) (N₀ := N₀)
    (fun t ht => by
      have h := congrArg Complex.re (hexp t ht)
      simpa using h)
    (fun t ht => (Complex.abs_re_le_norm (e t)).trans (he t ht))
    hmax

/-- Direct bridge from `SLC.Spectral.row_expansion` to `Supported r k`. -/
theorem supported_of_row_expansion {W : Type*} [AddCommGroup W] [Module ℂ W]
    (A : Module.End ℂ W) (G : W →ₗ[ℂ] ℂ) {r : ℝ} (hr : 1 < r) (k : ℕ)
    {s : Finset ℂ} {D : ℕ} {v : W} {p : ℂ → W}
    (hv : v = ∑ u ∈ s, p u)
    (hnil : ∀ u ∈ s, (SLC.Spectral.shift A u ^ (D + 1)) (p u) = 0)
    (hmax : SLC.Spectral.MaxOrder s (D + 1) (SLC.Spectral.rowCoeff A G p) r k)
    {e f : ℕ → ℝ} {C : ℝ} {m N₀ : ℕ}
    (hexp : ∀ t ≥ N₀, f t = e t + (G ((A ^ t) v)).re)
    (he : ∀ t ≥ N₀, |e t| ≤ C * (t : ℝ) ^ m) :
    Supported r k f :=
  supported_of_expansion hr k
    (fun t ht => by
      rw [hexp t ht, SLC.Spectral.row_expansion A G hv hnil t])
    he hmax

private theorem minor_not_margin {r : ℝ} (hr : 0 < r) {k : ℕ} {f : ℕ → ℝ}
    (hmin : Minor r k f) (hmar : Margin r k f) : False := by
  obtain ⟨c, hc, N₁, hN₁⟩ := hmar
  obtain ⟨N₂, hN₂⟩ := hmin (c / 2) (half_pos hc)
  let t := max (max N₁ N₂) 1
  have h1 := hN₁ t (le_trans (le_max_left _ _) (le_max_left _ _))
  have h2 := (abs_le.mp (hN₂ t (le_trans (le_max_right _ _) (le_max_left _ _)))).2
  have hm : 0 < monomial r k t := monomial_pos hr k (by omega : 0 < t)
  have hlt : c / 2 * monomial r k t < c * monomial r k t :=
    mul_lt_mul_of_pos_right (half_lt_self hc) hm
  linarith

private theorem minor_sub {r : ℝ} {k : ℕ} {f g : ℕ → ℝ}
    (hf : Minor r k f) (hg : Minor r k g) : Minor r k (fun t => f t - g t) := by
  have hg' : Minor r k (fun t => -g t) := by
    intro ε hε
    obtain ⟨N, hN⟩ := hg ε hε
    exact ⟨N, fun t ht => by simpa [abs_neg] using hN t ht⟩
  simpa [sub_eq_add_neg] using hf.add hg'

/-- A vector whose trajectory is `Supported r k` cannot have any nonzero generalized
eigenvector component at `(q, l) > (r, k)`. -/
theorem chain_vanish_of_supported {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    (A : Y →ₗ[ℝ] Y) (g : Y →ₗ[ℝ] ℝ) {r q : ℝ} (hr : 0 < r) (hq : 0 < q)
    {k D : ℕ} {w : Y}
    (hsup : Supported r k (fun t => g (A^[t] w)))
    (hnil : chain A q w (D + 1) = 0)
    {l : ℕ} (hl : l ≤ D) (hord : r < q ∨ (q = r ∧ k < l)) :
    g (chain A q w l) = 0 := by
  classical
  by_contra hnz
  let S : Finset ℕ := (range (D + 1)).filter (fun d => g (chain A q w d) ≠ 0)
  have hlS : l ∈ S := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hl), hnz⟩
  let m := S.max' ⟨l, hlS⟩
  have hmS : m ∈ S := max'_mem S ⟨l, hlS⟩
  have hm_le : m ≤ D := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hmS).1)
  have hm_nz : g (chain A q w m) ≠ 0 := (mem_filter.mp hmS).2
  have hlm : l ≤ m := le_max' S l hlS
  have hear : Earlier r k q m := by
    rcases hord with hlt | ⟨rfl, hkl⟩
    · exact .inl hlt
    · exact .inr ⟨rfl, lt_of_lt_of_le hkl hlm⟩
  have h_above : ∀ d ≤ D, m < d → g (chain A q w d) = 0 := by
    intro d hd hmd
    by_contra hdnz
    have hdS : d ∈ S := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hd), hdnz⟩
    exact absurd (le_max' S d hdS) (not_le_of_gt hmd)
  have h_f_minor : Minor q m (fun t => g (A^[t] w)) := by
    obtain ⟨C, N, hC⟩ := hsup.bound hr
    exact Minor.of_bound hr hear C N hC
  have h_other : Minor q m (fun t => ∑ d ∈ (range (D + 1)).erase m, termAt A g q w d t) := by
    refine Minor.sum hq _ _ (fun d hd => ?_)
    have hd_ne : d ≠ m := (mem_erase.mp hd).1
    have hd_le : d ≤ D := Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp hd).2)
    refine other_orders A g hq hq w d (fun hdnz => ?_)
    have hdm : d ≤ m := le_of_not_gt (fun hgt => hdnz (h_above d hd_le hgt))
    exact .inr ⟨rfl, lt_of_le_of_ne hdm hd_ne⟩
  have h_eq : (fun t => termAt A g q w m t) =
      fun t => g (A^[t] w) - ∑ d ∈ (range (D + 1)).erase m, termAt A g q w d t := by
    funext t
    rw [row_jordan A g w hq hnil t, ← add_sum_erase (range (D + 1)) (fun d => termAt A g q w d t)
      (mem_range.mpr (Nat.lt_succ_of_le hm_le))]
    ring
  have h_lead_minor : Minor q m (termAt A g q w m) := by
    change Minor q m (fun t => termAt A g q w m t)
    rw [h_eq]
    exact minor_sub h_f_minor h_other
  rcases lt_or_gt_of_ne hm_nz with hneg | hpos
  · have h_neg_minor : Minor q m (fun t => -termAt A g q w m t) := by
      intro ε hε
      obtain ⟨N, hN⟩ := h_lead_minor ε hε
      exact ⟨N, fun t ht => by simpa [abs_neg] using hN t ht⟩
    have h_neg_eq : (fun t => -termAt A g q w m t) =
        wave q m (fun _ => q⁻¹ ^ m * (-g (chain A q w m))) := by
      funext t
      simp only [termAt, wave]
      ring
    rw [h_neg_eq] at h_neg_minor
    exact minor_not_margin hq h_neg_minor
      (wave_positive hq m (mul_pos (by positivity) (neg_pos.mpr hneg)))
  · exact minor_not_margin hq h_lead_minor
      (wave_positive hq m (mul_pos (by positivity) hpos))

end SLC.PeriodShift

namespace SLC.PeriodShift.Matrices

open Finset Transfer

variable {n : ℕ} {I J : Type} [Fintype I]

theorem iterate_realRows_of_span {T : Fin n → Z n} {G : J → Q n} {V : I → Q n}
    {w : R n} {a : I → ℝ} (ha : w = ∑ i, a i • up (V i)) (j : J) (t : ℕ) :
    realRows G j ((realUpdate T)^[t] w) =
      ∑ i, a i * realRows G j ((realUpdate T)^[t] (up (V i))) := by
  have heq : (realUpdate T)^[t] (∑ i, a i • up (V i)) =
      ∑ i, a i • ((realUpdate T)^[t] (up (V i))) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih, map_sum]
      refine sum_congr rfl (fun i _ => ?_)
      rw [map_smul, Function.iterate_succ_apply']
  rw [ha, heq, map_sum]
  exact sum_congr rfl (fun i _ => by rw [map_smul, smul_eq_mul])

theorem response_eq_of_span {T : Fin n → Z n} {G : J → Q n} {V : I → Q n}
    {b : Z n} {a : I → ℝ} (ha : embed b = ∑ i, a i • up (V i)) (j : J) (t : ℕ) :
    response (update T) (guard G j) b t =
      ∑ i, a i * realRows G j ((realUpdate T)^[t] (up (V i))) := by
  have hpow : embed (power (update T) t b) = (realUpdate T)^[t] (embed b) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [power, AddMonoidHom.comp_apply, (compatible T G).update, ih,
        Function.iterate_succ_apply']
  change guard G j (power (update T) t b) = _
  rw [← (compatible T G).row, hpow]
  exact iterate_realRows_of_span ha j t

/-- Concrete spectral witness for row `j`:
- If `σ j = none`, the generators `V i` are annihilated by `G j` under all iterates of `T`,
  and the base orbit satisfies row `j` eventually.
- If `σ j = some (r, k)` with `1 < r`, both the base orbit slack and every generator orbit
  `G j (T^t (V i))` have complex Jordan expansions with `MaxOrder` at most `(r, k)`
  (up to a polynomially bounded remainder for the base orbit). -/
def RowSpectral (T : Fin n → Z n) (d : ℕ → Z n) (G : J → Q n) (h : J → ℕ → ℚ)
    (x : Z n) (V : I → Q n) (roots : Finset ℝ) (D : ℕ)
    (σ : J → Option (ℝ × ℕ)) (j : J) : Prop :=
  match σ j with
  | none =>
      (∀ i : I, ∀ t : ℕ, realRows G j ((realUpdate T)^[t] (up (V i))) = 0) ∧
      ∃ N, ∀ t ≥ N, h j t ≤ ∑ i, G j i * orbit (update T) d x t i
  | some (r, k) =>
      r ∈ roots ∧ 1 < r ∧ k ≤ D ∧
      (∃ (s : Finset ℂ) (c₀ : ℂ → ℕ → ℂ) (e : ℕ → ℝ) (C : ℝ) (m N₀ : ℕ),
        (∀ t ≥ N₀, slack (update T) d (guard G j) (fun t => h j t) x t =
          e t + (∑ u ∈ s, ∑ l ∈ range (D + 1),
            SLC.Spectral.jordanTerm u l (c₀ u l) t).re) ∧
        (∀ t ≥ N₀, |e t| ≤ C * (t : ℝ) ^ m) ∧
        SLC.Spectral.MaxOrder s (D + 1) c₀ r k) ∧
      ∀ i : I, ∃ (sᵢ : Finset ℂ) (cᵢ : ℂ → ℕ → ℂ),
        (∀ t, realRows G j ((realUpdate T)^[t] (up (V i))) =
          (∑ u ∈ sᵢ, ∑ l ∈ range (D + 1),
            SLC.Spectral.jordanTerm u l (cᵢ u l) t).re) ∧
        SLC.Spectral.MaxOrder sᵢ (D + 1) cᵢ r k

/-- Spectral expansion witness bundling `RowSpectral` across all guard rows. -/
structure SpectralWitness (T : Fin n → Z n) (d : ℕ → Z n) (G : J → Q n) (h : J → ℕ → ℚ)
    (x : Z n) (V : I → Q n) (roots : Finset ℝ) (D : ℕ)
    (σ : J → Option (ℝ × ℕ)) : Prop where
  row : ∀ j, RowSpectral T d G h x V roots D σ j

variable (T : Fin n → Z n) (d : ℕ → Z n) (G : J → Q n) (h : J → ℕ → ℚ)
    (x : Z n) (V : I → Q n) (roots : Finset ℝ) (D : ℕ) (σ : J → Option (ℝ × ℕ))

/-- Discharge the abstract `Data` predicate of `PeriodMatrices` from concrete
Jordan spectral expansions. -/
theorem data_of_spectral
    (pos : ∀ q ∈ roots, 0 < q)
    (spec : SpectralWitness T d G h x V roots D σ) :
    ∀ j, Data T d G h x V roots D σ j := by
  intro j
  have hj := spec.row j
  unfold Data
  unfold RowSpectral at hj
  cases eσ : σ j with
  | none =>
    rw [eσ] at hj
    obtain ⟨hzero, hval⟩ := hj
    refine ⟨fun b hb t => ?_, hval⟩
    obtain ⟨a, ha⟩ := hb
    rw [response_eq_of_span ha j t]
    exact sum_eq_zero (fun i _ => by rw [hzero i t, mul_zero])
  | some p =>
    obtain ⟨r, k⟩ := p
    rw [eσ] at hj
    obtain ⟨hmem, hr1, hkD, ⟨s, c₀, e, C, m, N₀, hexp, he, hmax⟩, hgen⟩ := hj
    have hrpos : 0 < r := zero_lt_one.trans hr1
    have hbase : Supported r k (slack (update T) d (guard G j) (fun t => h j t) x) :=
      supported_of_expansion hr1 k hexp he hmax
    have hgen_sup : ∀ i : I,
        Supported r k (fun t => realRows G j ((realUpdate T)^[t] (up (V i)))) := by
      intro i
      obtain ⟨sᵢ, cᵢ, hᵢexp, hᵢmax⟩ := hgen i
      exact supported_of_expansion hr1 k (e := fun _ => 0) (C := 0) (m := 0) (N₀ := 0)
        (fun t _ => by simp [hᵢexp t])
        (fun t _ => by simp)
        hᵢmax
    have hspan_sup : ∀ w : R n, Span V w →
        Supported r k (fun t => realRows G j ((realUpdate T)^[t] w)) := by
      rintro w ⟨a, ha⟩
      have heq : (fun t => realRows G j ((realUpdate T)^[t] w)) =
          fun t => ∑ i, a i * realRows G j ((realUpdate T)^[t] (up (V i))) := by
        funext t
        exact iterate_realRows_of_span ha j t
      rw [heq]
      exact Supported.sum hrpos univ _ (fun i _ => (hgen_sup i).smul hrpos (a i))
    refine ⟨hmem, hkD, hbase, ?_, ?_⟩
    · intro b hb
      obtain ⟨a, ha⟩ := hb
      have heq : response (update T) (guard G j) b =
          fun t => ∑ i, a i * realRows G j ((realUpdate T)^[t] (up (V i))) := by
        funext t
        exact response_eq_of_span ha j t
      rw [heq]
      exact Supported.sum hrpos univ _ (fun i _ => (hgen_sup i).smul hrpos (a i))
    · intro q hq w hw hnil l hl hord
      exact chain_vanish_of_supported (realUpdate T) (realRows G j) hrpos (pos q hq)
        (hspan_sup w hw) hnil hl hord

/-- `Matrices.integer_shift` discharged directly from `SpectralWitness`. -/
theorem integer_shift_of_spectral [Fintype J]
    (pos : ∀ q ∈ roots, 0 < q)
    (spec : SpectralWitness T d G h x V roots D σ)
    (real : ∀ q ∈ roots, System T G V D σ q) :
    ∃ b : Z n, Span V (embed b) ∧ ∃ N, ∀ t ≥ N, ∀ j,
      h j t ≤ ∑ i, G j i * orbit (update T) d (x + b) t i :=
  integer_shift T d G h x V roots D σ pos
    (data_of_spectral T d G h x V roots D σ pos spec) real

/-- Membership in the rational kernel of a family of linear forms `L : K → Q n`. -/
def RatKernel {K : Type} (L : K → Q n) (w : Q n) : Prop :=
  ∀ k : K, ∑ a, L k a * w a = 0

/-- Membership in the `ℚ`-span of `V : I → Q n`. -/
def RatSpan (V : I → Q n) (w : Q n) : Prop :=
  ∃ c : I → ℚ, w = ∑ i, c i • V i

/-- If every generator `V i` lies in the rational kernel of `L`, then every vector in
the real scalar extension `Span V` satisfies all extended real equations `realRows L k w = 0`. -/
theorem realRows_eq_zero_of_ratKernel {K : Type} (L : K → Q n) (V : I → Q n)
    (hV : ∀ i, RatKernel L (V i)) {w : R n} (hw : Span V w) :
    ∀ k : K, realRows L k w = 0 := by
  obtain ⟨a, rfl⟩ := hw
  intro k
  rw [map_sum]
  refine sum_eq_zero (fun i _ => ?_)
  rw [map_smul, smul_eq_mul]
  have hup : realRows L k (up (V i)) = ((∑ m, L k m * V i m : ℚ) : ℝ) := by
    change (∑ m, (L k m : ℝ) * (V i m : ℝ)) = _
    simp
  rw [hup, hV i k, Rat.cast_zero, mul_zero]

/-- If `V : I → Q n` spans `{ w : Q n | ∀ k : K, ∑ a, L k a * w a = 0 }` over `ℚ`,
then the real scalar extension `V_ℝ = Span V` satisfies all extended real linear equations
`∀ k : K, realRows L k w = 0`. -/
theorem rational_kernel_closure {K : Type} [Fintype K] (L : K → Q n) (V : I → Q n)
    (hbasis : ∀ w : Q n, RatKernel L w ↔ RatSpan V w)
    {w : R n} (hw : Span V w) :
    ∀ k : K, realRows L k w = 0 := by
  have hV : ∀ i, RatKernel L (V i) := by
    classical
    intro i
    refine (hbasis (V i)).mpr ⟨fun j => if i = j then 1 else 0, ?_⟩
    simp [ite_smul]
  exact realRows_eq_zero_of_ratKernel L V hV hw

theorem up_mem_span_of_ratSpan (V : I → Q n) {v : Q n} (hv : RatSpan V v) :
    Span V (up v) := by
  obtain ⟨c, rfl⟩ := hv
  refine ⟨fun i => (c i : ℝ), ?_⟩
  funext j
  simp [up, sum_apply, Rat.cast_sum, Rat.cast_mul]

theorem span_smul (V : I → Q n) (c : ℝ) {w : R n} (hw : Span V w) :
    Span V (c • w) := by
  obtain ⟨a, rfl⟩ := hw
  refine ⟨fun i => c * a i, ?_⟩
  rw [smul_sum]
  exact sum_congr rfl (fun i _ => by rw [smul_smul])

theorem span_sub (V : I → Q n) {w₁ w₂ : R n} (h₁ : Span V w₁) (h₂ : Span V w₂) :
    Span V (w₁ - w₂) := by
  obtain ⟨a₁, rfl⟩ := h₁
  obtain ⟨a₂, rfl⟩ := h₂
  refine ⟨fun i => a₁ i - a₂ i, ?_⟩
  rw [← sum_sub_distrib]
  exact sum_congr rfl (fun i _ => by rw [sub_smul])

theorem span_realUpdate (T : Fin n → Z n) (V : I → Q n)
    (hinv : ∀ i, RatSpan V (fun m => ∑ j, (T m j : ℚ) * V i j))
    {w : R n} (hw : Span V w) :
    Span V (realUpdate T w) := by
  have hgen : ∀ i, Span V (realUpdate T (up (V i))) := by
    intro i
    have heq : realUpdate T (up (V i)) = up (fun m => ∑ j, (T m j : ℚ) * V i j) := by
      funext m
      change (∑ j, (T m j : ℝ) * (V i j : ℝ)) = ((∑ j, (T m j : ℚ) * V i j : ℚ) : ℝ)
      simp
    rw [heq]
    exact up_mem_span_of_ratSpan V (hinv i)
  obtain ⟨a, rfl⟩ := hw
  rw [map_sum]
  choose c hc using hgen
  refine ⟨fun k => ∑ i, a i * c i k, ?_⟩
  have hterm : ∀ i, realUpdate T (a i • up (V i)) = ∑ k, (a i * c i k) • up (V k) := by
    intro i
    rw [map_smul, hc i, smul_sum]
    exact sum_congr rfl (fun k _ => by rw [smul_smul])
  simp_rw [hterm]
  rw [sum_comm]
  exact sum_congr rfl (fun k _ => by
    have : (∑ i, a i * c i k) • up (V k) = ∑ i, (a i * c i k) • up (V k) := by
      funext m
      simp [sum_apply, sum_mul]
    exact this.symm)

theorem span_chain (T : Fin n → Z n) (V : I → Q n)
    (hinv : ∀ i, RatSpan V (fun m => ∑ j, (T m j : ℚ) * V i j))
    (q : ℝ) {w : R n} (hw : Span V w) (l : ℕ) :
    Span V (chain (realUpdate T) q w l) := by
  induction l with
  | zero => exact hw
  | succ l ih => exact span_sub V (span_realUpdate T V hinv ih) (span_smul V q ih)

end SLC.PeriodShift.Matrices
