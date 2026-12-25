module

public import Matveev.Baker.ValuesFrac
public import Matveev.BinomialDenom
public import Matveev.KummerField

/-!
# Baker's Chapter 3: Liouville at the points `l/k`

Blueprint C9e, part A. Let `k = 2^e`, `ω_r = e^{ℓ_r/k}`, `ωₙ = e^{ℓₙ/k}` (`fracRoots`, with
`ω^k = σ(α)`), and `K'` the number field they generate with `σ(K)` (`rootField`, C9a). The proxy
`ξ'(l) = Σ_i p(i) F_i(l/k) ∏ ω^{l λ_i}` (`ξFrac`, C9c) lies in `K'`. Multiplying by

`C = (k^h 2^{v₂(h!)})^{L+1} δ_α^{(N+1) l L}`     (`fracScale`)

makes it an algebraic integer: `k^h 2^{v₂(h!)} Δ(l/k + a; h) ∈ ℕ` (C9b, `cleared_F3`), and
`δ_α^{(N+1) l L} ∏ ω^{l λ}` is a product of the integers `δ_α ω` (`fracProd`). Its house is at
most `H = #box · P · A · G_α^{(N+1) l L}` (`fracHouse`, `A` from `binomNum_le`). The house
Liouville inequality in `K'` (C9a) with `[K':ℚ] ≤ D (kD)^{N+1}` gives

`ξ'_ℂ(l) ≠ 0  ⟹  1 ≤ C |ξ'_ℂ(l)| H^{D (kD)^{N+1}}`     (`one_le_liouville_frac`).
-/

@[expose] public section

open Polynomial Finset NumberField

namespace Matveev.Baker

/-- The roots `e^{ℓ_r/k}` and `e^{ℓₙ/k}` as one family indexed by `Fin (N+1)`. -/
noncomputable def fracRoots {N : ℕ} (ℓ : Fin N → ℂ) (ℓn : ℂ) (k : ℕ) : Fin (N + 1) → ℂ :=
  Fin.snoc (fun r ↦ Complex.exp (ℓ r / k)) (Complex.exp (ℓn / k))

/-- The scale `C = (k^h 2^{v₂(h!)})^{L+1} δ^{(N+1) l L}` clearing the proxy at `l/k`. -/
def fracScale (N e h L l δ : ℕ) : ℕ := ((2 ^ e) ^ h * twoFact h) ^ (L + 1) * δ ^ ((N + 1) * (l * L))

/-- The bound for the cleared polynomial factors. -/
noncomputable def fracA (e h l La L : ℕ) : ℝ :=
  (((2 : ℝ) ^ e) ^ h * 2 ^ h * 2 ^ (⌈(l : ℝ) / 2 ^ e + La⌉₊ + h + 1)) ^ (L + 1)

/-- The house bound `H = #box · P · A · G^{(N+1) l L}` for the cleared proxy. -/
noncomputable def fracHouse (N e h l La L P : ℕ) (G : ℝ) : ℝ :=
  (box3 N La L).card * (P * (fracA e h l La L * G ^ ((N + 1) * (l * L))))

lemma one_le_fracA (e h l La L : ℕ) : 1 ≤ fracA e h l La L :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_le_pow₀ (by norm_num))) (one_le_pow₀ (by norm_num)))
    (one_le_pow₀ (by norm_num)))

/-- **Cleared polynomial factor**: `(k^h 2^{v₂(h!)})^{L+1} F_i(l/k) ∈ ℕ`. -/
lemma cleared_F3 {R : Type*} [Field R] [CharZero R] {N : ℕ} (e h l L : ℕ) (i : Idx3 N)
    (hi : i.2.1 ≤ L) :
    (((2 : R) ^ e) ^ h * twoFact h) ^ (L + 1) * (F3 R h i).eval ((l : R) / 2 ^ e) =
      ((((2 ^ e) ^ h * twoFact h) ^ (L - i.2.1) * binomNum e l i.1 h ^ (i.2.1 + 1) : ℕ) : R) := by
  have hC := cleared_binomPoly (R := R) e l i.1 h
  rw [F3, bakerF, taylor_eval, eval_pow, show L + 1 = (L - i.2.1) + (i.2.1 + 1) by omega,
    pow_add, mul_assoc, ← mul_pow, hC]
  push_cast
  ring

/-- Size of the cleared polynomial factor. -/
lemma cleared_F3_le {N : ℕ} (e h l La L : ℕ) (i : Idx3 N) (hi1 : i.1 ≤ La) (hi : i.2.1 ≤ L) :
    ((((2 ^ e) ^ h * twoFact h) ^ (L - i.2.1) * binomNum e l i.1 h ^ (i.2.1 + 1) : ℕ) : ℝ) ≤
      fracA e h l La L := by
  set c : ℝ := ((2 : ℝ) ^ e) ^ h * 2 ^ h
  set G : ℝ := 2 ^ (⌈(l : ℝ) / 2 ^ e + La⌉₊ + h + 1)
  have hc1 : 1 ≤ c := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ (by norm_num)))
    (one_le_pow₀ (by norm_num))
  have hG1 : 1 ≤ G := one_le_pow₀ (by norm_num)
  have hT1 : ((2 : ℝ) ^ e) ^ h * (twoFact h : ℝ) ≤ c := by
    have : (twoFact h : ℝ) ≤ 2 ^ h := by exact_mod_cast twoFact_le h
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hT2 : ((2 : ℝ) ^ e) ^ h * (twoFact h : ℝ) ≤ c * G :=
    hT1.trans (le_mul_of_one_le_right (by linarith) hG1)
  have hB : (binomNum e l i.1 h : ℝ) ≤ c * G := by
    refine (binomNum_le e l i.1 h).trans ?_
    refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) ?_) (by positivity)
    have : ⌈(l : ℝ) / 2 ^ e + i.1⌉₊ ≤ ⌈(l : ℝ) / 2 ^ e + La⌉₊ :=
      Nat.ceil_mono (by have : (i.1 : ℝ) ≤ La := by exact_mod_cast hi1
                        linarith)
    omega
  push_cast
  calc ((((2 : ℝ) ^ e) ^ h * twoFact h) ^ (L - i.2.1) * (binomNum e l i.1 h : ℝ) ^ (i.2.1 + 1))
      ≤ (c * G) ^ (L - i.2.1) * (c * G) ^ (i.2.1 + 1) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hT2 _)
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hB _) (by positivity) (by positivity)
    _ = fracA e h l La L := by
        rw [← pow_add, show L - i.2.1 + (i.2.1 + 1) = L + 1 by omega]
        rfl

section Field

variable {F : Type*} [Field F] [NumberField F]

lemma house_natCast' (n : ℕ) : house (n : F) = n := by
  rw [← Int.cast_natCast, house_intCast]; simp

omit [NumberField F] in
/-- **Cleared exponential factor**:
`δ^{(N+1) l L} ∏_r ω_r^{l λ_r} ωₙ^{l λₙ} = δ^{rest} ∏_r (δ ω_r)^{l λ_r} (δ ωₙ)^{l λₙ}`. -/
lemma fracProd_eq {N : ℕ} (δ l L : ℕ) (ω : Fin N → F) (ωn : F) (lam : (Fin N → ℕ) × ℕ)
    (hlam : (∀ r, lam.1 r ≤ L) ∧ lam.2 ≤ L) :
    (δ : F) ^ ((N + 1) * (l * L)) * ((∏ r, ω r ^ (l * lam.1 r)) * ωn ^ (l * lam.2)) =
      (δ : F) ^ ((N + 1) * (l * L) - (∑ r, l * lam.1 r + l * lam.2)) *
        ((∏ r, ((δ : F) * ω r) ^ (l * lam.1 r)) * ((δ : F) * ωn) ^ (l * lam.2)) := by
  have hsum : ∑ r, l * lam.1 r + l * lam.2 ≤ (N + 1) * (l * L) := by
    have h1 : ∑ r, l * lam.1 r ≤ ∑ _r : Fin N, l * L :=
      sum_le_sum fun r _ ↦ Nat.mul_le_mul_left l (hlam.1 r)
    have h2 : l * lam.2 ≤ l * L := Nat.mul_le_mul_left l hlam.2
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
    nlinarith
  simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
  rw [show (δ : F) ^ ((N + 1) * (l * L)) = (δ : F) ^ ((N + 1) * (l * L) -
      (∑ r, l * lam.1 r + l * lam.2)) * ((δ : F) ^ (∑ r, l * lam.1 r) * (δ : F) ^ (l * lam.2)) by
    rw [← pow_add, ← pow_add, Nat.sub_add_cancel hsum]]
  ring

omit [NumberField F] in
lemma isIntegral_fracProd {N : ℕ} (δ l : ℕ) (ω : Fin N → F) (ωn : F) (lam : (Fin N → ℕ) × ℕ)
    (hω : ∀ r, IsIntegral ℤ ((δ : F) * ω r)) (hωn : IsIntegral ℤ ((δ : F) * ωn)) (n : ℕ) :
    IsIntegral ℤ ((δ : F) ^ n *
      ((∏ r, ((δ : F) * ω r) ^ (l * lam.1 r)) * ((δ : F) * ωn) ^ (l * lam.2))) :=
  ((isIntegral_natCast δ).pow _).mul ((IsIntegral.prod _ fun r _ ↦ (hω r).pow _).mul
    (hωn.pow _))

lemma house_fracProd_le {N : ℕ} (δ l L : ℕ) (ω : Fin N → F) (ωn : F) (lam : (Fin N → ℕ) × ℕ)
    (hlam : (∀ r, lam.1 r ≤ L) ∧ lam.2 ≤ L) {G : ℝ} (hδG : (δ : ℝ) ≤ G)
    (hω : ∀ r, house ((δ : F) * ω r) ≤ G) (hωn : house ((δ : F) * ωn) ≤ G) :
    house ((δ : F) ^ ((N + 1) * (l * L)) * ((∏ r, ω r ^ (l * lam.1 r)) * ωn ^ (l * lam.2))) ≤
      G ^ ((N + 1) * (l * L)) := by
  have hG0 : 0 ≤ G := (Nat.cast_nonneg δ).trans hδG
  have hsum : ∑ r, l * lam.1 r + l * lam.2 ≤ (N + 1) * (l * L) := by
    have h1 : ∑ r, l * lam.1 r ≤ ∑ _r : Fin N, l * L :=
      sum_le_sum fun r _ ↦ Nat.mul_le_mul_left l (hlam.1 r)
    have h2 : l * lam.2 ≤ l * L := Nat.mul_le_mul_left l hlam.2
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
    nlinarith
  rw [fracProd_eq δ l L ω ωn lam hlam]
  set n := (N + 1) * (l * L) - (∑ r, l * lam.1 r + l * lam.2)
  calc house ((δ : F) ^ n * ((∏ r, ((δ : F) * ω r) ^ (l * lam.1 r)) *
        ((δ : F) * ωn) ^ (l * lam.2)))
      ≤ house ((δ : F) ^ n) * (house (∏ r, ((δ : F) * ω r) ^ (l * lam.1 r)) *
          house (((δ : F) * ωn) ^ (l * lam.2))) :=
        (house_mul_le _ _).trans (mul_le_mul_of_nonneg_left (house_mul_le _ _) (house_nonneg _))
    _ ≤ G ^ n * ((∏ r, G ^ (l * lam.1 r)) * G ^ (l * lam.2)) := by
        have e1 : house ((δ : F) ^ n) ≤ G ^ n := by
          rw [← Nat.cast_pow, house_natCast']; push_cast
          exact pow_le_pow_left₀ (Nat.cast_nonneg δ) hδG n
        have e2 : house (∏ r, ((δ : F) * ω r) ^ (l * lam.1 r)) ≤ ∏ r, G ^ (l * lam.1 r) :=
          (AlgData.house_prod_le' _ _).trans (Finset.prod_le_prod₀ (fun r _ ↦ house_nonneg _)
            fun r _ ↦ (house_pow _ _).le.trans (pow_le_pow_left₀ (house_nonneg _) (hω r) _))
        have e3 : house (((δ : F) * ωn) ^ (l * lam.2)) ≤ G ^ (l * lam.2) :=
          (house_pow _ _).le.trans (pow_le_pow_left₀ (house_nonneg _) hωn _)
        exact mul_le_mul e1 (mul_le_mul e2 e3 (house_nonneg _) (by positivity))
          (mul_nonneg (house_nonneg _) (house_nonneg _)) (by positivity)
    _ = G ^ ((N + 1) * (l * L)) := by
        rw [prod_pow_eq_pow_sum, ← pow_add, ← pow_add, Nat.sub_add_cancel hsum]

end Field

namespace AlgData

variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ}
  {ℓ : Fin N → ℂ} {ℓn : ℂ}

variable (A) in
/-- The `α`'s as one family indexed by `Fin (N+1)`. -/
def fracAlphas : Fin (N + 1) → K := Fin.snoc A.α A.αn

omit [NumberField K] in
lemma fracRoots_pow (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) {k : ℕ} (hk : k ≠ 0) (i : Fin (N + 1)) :
    fracRoots ℓ ℓn k i ^ k = σ (A.fracAlphas i) := by
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  refine Fin.lastCases ?_ (fun r ↦ ?_) i
  · simp only [fracRoots, fracAlphas, Fin.snoc_last]
    rw [← Complex.exp_natCast_mul, mul_div_cancel₀ _ hk', hℓn]
  · simp only [fracRoots, fracAlphas, Fin.snoc_castSucc]
    rw [← Complex.exp_natCast_mul, mul_div_cancel₀ _ hk', hℓ r]

/-- **Liouville at `l/k`.** With `k = 2^e`, if the complex proxy `ξ'_ℂ(l)` is nonzero then
`1 ≤ C |ξ'_ℂ(l)| H^{D (kD)^{N+1}}` with `C = fracScale`, `H = fracHouse`. -/
theorem one_le_liouville_frac (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) {δa : ℕ} (hδa : 0 < δa) {Ga : ℝ} (hδGa : (δa : ℝ) ≤ Ga)
    (iα : ∀ r, IsIntegral ℤ ((δa : K) * A.α r)) (iαn : IsIntegral ℤ ((δa : K) * A.αn))
    (gα : ∀ r, house ((δa : K) * A.α r) ≤ Ga) (gαn : house ((δa : K) * A.αn) ≤ Ga)
    {La L h e k l P : ℕ} (hke : k = 2 ^ e) (p : Idx3 N → ℤ) (hP : 1 ≤ P)
    (hp : ∀ i ∈ box3 N La L, (p i).natAbs ≤ P)
    (hξ : ξFrac (box3 N La L) p h k l (fun r ↦ Complex.exp (ℓ r / k))
      (Complex.exp (ℓn / k)) ≠ 0) :
    1 ≤ fracScale N e h L l δa *
      ‖ξFrac (box3 N La L) p h k l (fun r ↦ Complex.exp (ℓ r / k)) (Complex.exp (ℓn / k))‖ *
      fracHouse N e h l La L P Ga ^ (Module.finrank ℚ K * (k * Module.finrank ℚ K) ^ (N + 1)) := by
  classical
  have hk0 : 0 < k := hke ▸ Nat.two_pow_pos e
  set ω := fracRoots ℓ ℓn k with hωdef
  have hω : ∀ i, ω i ^ k = σ (A.fracAlphas i) := fracRoots_pow hℓ hℓn hk0.ne'
  have : NumberField (rootField σ ω) := numberField_rootField σ ω hk0 hω
  let ωK : Fin N → rootField σ ω := fun r ↦ rootFieldω σ ω (Fin.castSucc r)
  let ωnK : rootField σ ω := rootFieldω σ ω (Fin.last N)
  set ξ' := ξFrac (box3 N La L) p h k l ωK ωnK with hξ'
  let τ : rootField σ ω →+* ℂ := (rootField σ ω).val.toRingHom
  have hτξ : τ ξ' = ξFrac (box3 N La L) p h k l (fun r ↦ Complex.exp (ℓ r / k))
      (Complex.exp (ℓn / k)) := by
    rw [hξ', map_ξFrac]
    congr 1
    · funext r
      change ω (Fin.castSucc r) = _
      simp [hωdef, fracRoots, Fin.snoc_castSucc]
    · change ω (Fin.last N) = _
      simp [hωdef, fracRoots, Fin.snoc_last]
  -- the integral elements `δ ω`
  have iω : ∀ r, IsIntegral ℤ ((δa : rootField σ ω) * ωK r) := fun r ↦
    isIntegral_δω σ ω hk0 hω (i := Fin.castSucc r) (by simpa [fracAlphas] using iα r)
  have iωn : IsIntegral ℤ ((δa : rootField σ ω) * ωnK) :=
    isIntegral_δω σ ω hk0 hω (i := Fin.last N) (by simpa [fracAlphas] using iαn)
  have gω : ∀ r, house ((δa : rootField σ ω) * ωK r) ≤ Ga := fun r ↦
    house_δω_le σ ω hk0 hω hδGa (i := Fin.castSucc r) (by simpa [fracAlphas] using gα r)
  have gωn : house ((δa : rootField σ ω) * ωnK) ≤ Ga :=
    house_δω_le σ ω hk0 hω hδGa (i := Fin.last N) (by simpa [fracAlphas] using gαn)
  -- the cleared proxy as a sum of algebraic integers
  set nA : Idx3 N → ℕ := fun i ↦
    ((2 ^ e) ^ h * twoFact h) ^ (L - i.2.1) * binomNum e l i.1 h ^ (i.2.1 + 1)
  set b : Idx3 N → rootField σ ω := fun i ↦ (δa : rootField σ ω) ^ ((N + 1) * (l * L)) *
    ((∏ r, ωK r ^ (l * (lam3 i).1 r)) * ωnK ^ (l * (lam3 i).2))
  have hx : ((fracScale N e h L l δa : ℕ) : rootField σ ω) * ξ' =
      ∑ i ∈ box3 N La L, (p i : rootField σ ω) * (nA i : rootField σ ω) * b i := by
    rw [hξ', ξFrac, mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    obtain ⟨-, hi2⟩ := mem_box3.mp hi
    obtain ⟨hi0, -, -⟩ := mem_box.mp hi2
    have hc := cleared_F3 (R := rootField σ ω) e h l L i hi0
    have hk' : ((k : ℕ) : rootField σ ω) = (2 : rootField σ ω) ^ e := by rw [hke]; push_cast; rfl
    rw [hk']
    simp only [nA, b, fracScale]
    rw [← hc]
    push_cast
    ring
  have hbI : ∀ i ∈ box3 N La L, IsIntegral ℤ (b i) := fun i hi ↦ by
    obtain ⟨-, hi2⟩ := mem_box3.mp hi
    obtain ⟨-, h1, h2⟩ := mem_box.mp hi2
    simp only [b]
    rw [fracProd_eq δa l L ωK ωnK (lam3 i) ⟨h1, h2⟩]
    exact isIntegral_fracProd δa l ωK ωnK (lam3 i) iω iωn _
  have hxI : IsIntegral ℤ (((fracScale N e h L l δa : ℕ) : rootField σ ω) * ξ') := by
    rw [hx]
    exact IsIntegral.sum _ fun i hi ↦
      ((isIntegral_intCast _).mul (isIntegral_natCast _)).mul (hbI i hi)
  have hGa1 : 1 ≤ Ga := le_trans (by exact_mod_cast hδa) hδGa
  have hxH : house (((fracScale N e h L l δa : ℕ) : rootField σ ω) * ξ') ≤
      fracHouse N e h l La L P Ga := by
    rw [hx]
    refine (house_sum_le_sum_house _ _).trans ?_
    rw [fracHouse, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun i hi ↦ ?_
    obtain ⟨hi1, hi2⟩ := mem_box3.mp hi
    obtain ⟨hi0, h1, h2⟩ := mem_box.mp hi2
    have e1 : house ((p i : rootField σ ω)) ≤ P := by
      rw [house_intCast, Int.cast_abs]
      have : ((p i).natAbs : ℝ) ≤ P := by exact_mod_cast hp i hi
      rwa [Nat.cast_natAbs, Int.cast_abs] at this
    have e2 : house ((nA i : ℕ) : rootField σ ω) ≤ fracA e h l La L := by
      rw [house_natCast']; exact cleared_F3_le e h l La L i hi1 hi0
    have e3 : house (b i) ≤ Ga ^ ((N + 1) * (l * L)) :=
      house_fracProd_le δa l L ωK ωnK (lam3 i) ⟨h1, h2⟩ hδGa gω gωn
    calc house ((p i : rootField σ ω) * (nA i : rootField σ ω) * b i)
        ≤ house ((p i : rootField σ ω)) * house ((nA i : rootField σ ω)) * house (b i) :=
          (house_mul_le _ _).trans (mul_le_mul_of_nonneg_right (house_mul_le _ _)
            (house_nonneg _))
      _ ≤ P * fracA e h l La L * Ga ^ ((N + 1) * (l * L)) :=
          mul_le_mul (mul_le_mul e1 e2 (house_nonneg _) (Nat.cast_nonneg _)) e3 (house_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (one_le_fracA _ _ _ _ _)))
      _ = _ := by ring
  -- nonvanishing
  have hξ'0 : ξ' ≠ 0 := fun h0 ↦ hξ (by rw [← hτξ, h0, map_zero])
  have hC0 : 0 < fracScale N e h L l δa := by
    unfold fracScale
    exact Nat.mul_pos (Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos e))
      (twoFact_pos h))) (Nat.pow_pos hδa)
  have hx0 : (((fracScale N e h L l δa : ℕ) : rootField σ ω) * ξ') ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hC0.ne') hξ'0
  have hL := one_le_norm_mul_house_pow τ hxI hx0
  have hτx : ‖τ (((fracScale N e h L l δa : ℕ) : rootField σ ω) * ξ')‖ = fracScale N e h L l δa *
      ‖ξFrac (box3 N La L) p h k l (fun r ↦ Complex.exp (ℓ r / k)) (Complex.exp (ℓn / k))‖ := by
    rw [map_mul, map_natCast, hτξ, norm_mul, Complex.norm_natCast]
  -- the degree
  have hdeg := finrank_rootField_le σ ω hk0 hω
  have hH1 : 1 ≤ fracHouse N e h l La L P Ga := by
    have hc : (1 : ℝ) ≤ (box3 N La L).card := by
      rw [card_box3]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact one_le_mul_of_one_le_of_one_le hc (one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast hP) (one_le_mul_of_one_le_of_one_le (one_le_fracA _ _ _ _ _)
        (one_le_pow₀ hGa1)))
  have hpow : house (((fracScale N e h L l δa : ℕ) : rootField σ ω) * ξ') ^
      (Module.finrank ℚ (rootField σ ω) - 1) ≤
      fracHouse N e h l La L P Ga ^ (Module.finrank ℚ K * (k * Module.finrank ℚ K) ^ (N + 1)) :=
    (pow_le_pow_left₀ (house_nonneg _) hxH _).trans
      (pow_le_pow_right₀ hH1 ((Nat.sub_le _ _).trans hdeg))
  rw [hτx] at hL
  calc (1 : ℝ) ≤ _ := hL
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

end AlgData

end Matveev.Baker
