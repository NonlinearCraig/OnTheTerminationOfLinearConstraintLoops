module

public import Matveev.ExpPart
public import Matveev.Coeffs9
public import Matveev.GenBinom
public import Matveev.Cited.MatveevLemma81
public import Mathlib.RingTheory.Binomial

/-!
# The coefficients (9.8) of the system (9.9), for `s = 0`

Blueprint M6c3c2, item 4. The data: a number field `K`, `σ : K →+* ℂ`, `α_j ∈ K` with
logarithms `ℓ_j`, the lattice `𝓜ₙ = fracMult σ α ℓ` of index `N`, the integer coefficients
`b_j` with a distinguished index `j₀` (playing [M]'s `n`), and a set `𝓛₀` with `l − v₀ ∈ 𝓜ₙ`.
The multi-index `m̃' = (m₀, m₁, …, m_{n−1})` is `m : ι → ℕ`: `m j₀` is the order `m₀` of the
derivative in `z`, and `m j` (`j ≠ j₀`) is the order of `∂_j`.

For `x ∈ ℤ` (`s = 0`), the coefficient of `p(l₀, l)` in the equation `(x, m)` is
`a(x, m)(l₀, l) = d₀(m₀) · hasse_{m₀}(Δ(·, l₀, H))(2^S x) · Δ(Nχ̃(l − w₀), m̃) · ᾱ^{x(l − v₀)}`
(`coeff`). Here:
* `d₀(m₀)` is the denominator of Lemma 8.1 (`d0`);
* `Nχ̃(l − w₀)_j = b_{j₀}k_j − b_jk_{j₀}` with `k = N(l − w₀) ∈ ℤⁿ` (`kInt`);
* `Δ(y, m̃) = ∏_{j ≠ j₀} Δ(y_j, m_j)` (`binomPart`).

The first two factors are integers (`polyPart_isInt`, `binomPart_isInt`). For the binomial
part this is `Δ(y, k) = multichoose y k ∈ ℤ` for `y ∈ ℤ` (`mBinom_eval_int`).
-/

@[expose] public section

open Polynomial Finset Real

namespace Matveev

/-- `∏_{i<k} (y + i) = (ascPochhammer ℤ k)(y)`. -/
lemma prod_range_add_eq_ascPochhammer (k : ℕ) (y : ℤ) :
    ∏ i ∈ range k, (y + i) = (ascPochhammer ℤ k).eval y := by
  induction k with
  | zero => simp
  | succ k ih => rw [prod_range_succ, ih, ascPochhammer_succ_eval]

/-- `Δ(y, k) = multichoose y k` for `y ∈ ℤ`; in particular `Δ(y, k) ∈ ℤ`. -/
lemma mBinom_eval_int (k : ℕ) (y : ℤ) :
    (mBinom ℚ k).eval (y : ℚ) = ((Ring.multichoose y k : ℤ) : ℚ) := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer y k
  rw [ascPochhammer_smeval_eq_eval, ← prod_range_add_eq_ascPochhammer, nsmul_eq_mul] at h
  have h' := congrArg (fun z : ℤ ↦ (z : ℚ)) h
  push_cast at h'
  have hk : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  rw [mBinom, eval_mul, eval_C, eval_prod]
  simp only [eval_add, eval_X, eval_C]
  rw [← h']
  field_simp

/-- `d₀(m₀)`: the common denominator of Lemma 8.1, for `l ≤ L₀`, `m ≤ m₀`. -/
noncomputable def d0 (H : ℕ) (hH : 1 ≤ H) (m₀ L₀ : ℕ) : ℕ :=
  (matveev_lemma81 H hH m₀ L₀).choose

lemma d0_pos (H : ℕ) (hH : 1 ≤ H) (m₀ L₀ : ℕ) : 0 < d0 H hH m₀ L₀ :=
  (matveev_lemma81 H hH m₀ L₀).choose_spec.1

lemma d0_le (H : ℕ) (hH : 1 ≤ H) (m₀ L₀ : ℕ) :
    (d0 H hH m₀ L₀ : ℝ) ≤ exp (1.03883 * H * m₀) :=
  (matveev_lemma81 H hH m₀ L₀).choose_spec.2.1

/-- The polynomial part `d₀(m₀) · hasse_{m₀}(Δ(·, l₀, H))(2^S x)` of (9.8). -/
noncomputable def polyPart (H : ℕ) (hH : 1 ≤ H) (L₀ S m₀ l₀ : ℕ) (x : ℤ) : ℚ :=
  d0 H hH m₀ L₀ * (hasseDeriv m₀ (genBinom ℚ H l₀)).eval ((2 ^ S * x : ℤ) : ℚ)

lemma polyPart_isInt (H : ℕ) (hH : 1 ≤ H) (L₀ S m₀ l₀ : ℕ) (hl₀ : l₀ ≤ L₀) (x : ℤ) :
    ∃ k : ℤ, polyPart H hH L₀ S m₀ l₀ x = k :=
  (matveev_lemma81 H hH m₀ L₀).choose_spec.2.2 _ l₀ hl₀ m₀ le_rfl

/-- The binomial part `Δ(Nχ̃(l − w₀), m̃) = ∏_{j ≠ j₀} Δ(b_{j₀}k_j − b_jk_{j₀}, m_j)`, for
`k = N(l − w₀) ∈ ℤⁿ`. -/
noncomputable def binomPart {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → ℤ) (j₀ : ι)
    (k : ι → ℤ) (m : ι → ℕ) : ℚ :=
  ∏ j ∈ univ.erase j₀, (mBinom ℚ (m j)).eval (((b j₀ * k j - b j * k j₀ : ℤ)) : ℚ)

lemma binomPart_isInt {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → ℤ) (j₀ : ι)
    (k : ι → ℤ) (m : ι → ℕ) : ∃ z : ℤ, binomPart b j₀ k m = z := by
  refine ⟨∏ j ∈ univ.erase j₀, Ring.multichoose (b j₀ * k j - b j * k j₀) (m j), ?_⟩
  rw [binomPart, Int.cast_prod]
  exact prod_congr rfl fun j _ ↦ mBinom_eval_int (m j) (b j₀ * k j - b j * k j₀)

variable {K : Type*} [Field K] {σ : K →+* ℂ} {ι : Type*} [Fintype ι] {α : ι → K} {ℓ : ι → ℂ}

/-- The integer coordinates `k = N(l − w₀)` of a point `l` with `l − v₀ ∈ 𝓜ₙ` ((9.7)). -/
noncomputable def kInt {l v₀ : ι → ℝ} (hl : l - v₀ ∈ fracMult σ α ℓ)
    (hN : (intLattice ι).relIndex (fracMult σ α ℓ) ≠ 0) (j : ι) : ℤ :=
  (nsmul_sub_shift_mem hl hN j).choose

lemma kInt_spec {l v₀ : ι → ℝ} (hl : l - v₀ ∈ fracMult σ α ℓ)
    (hN : (intLattice ι).relIndex (fracMult σ α ℓ) ≠ 0) (j : ι) :
    ((intLattice ι).relIndex (fracMult σ α ℓ) : ℝ) *
      (l j - shift ((intLattice ι).relIndex (fracMult σ α ℓ)) v₀ j) = kInt hl hN j :=
  (nsmul_sub_shift_mem hl hN j).choose_spec

lemma kInt_congr {l l' v₀ v₀' : ι → ℝ} (e1 : l = l') (e2 : v₀ = v₀')
    (hl : l - v₀ ∈ fracMult σ α ℓ) (hl' : l' - v₀' ∈ fracMult σ α ℓ)
    (hN : (intLattice ι).relIndex (fracMult σ α ℓ) ≠ 0) : kInt hl hN = kInt hl' hN := by
  subst e1 e2; rfl

/-- **The coefficients (9.8)** for `s = 0`: the coefficient of `p(l₀, l)` in the equation
`(x, m)` of (9.9). -/
noncomputable def coeff [CharZero K] [DecidableEq ι] (H : ℕ) (hH : 1 ≤ H) (L₀ S : ℕ) (b : ι → ℤ) (j₀ : ι)
    (v₀ : ι → ℝ) (𝓛 : Finset (ι → ℝ)) (h𝓛 : ∀ l ∈ 𝓛, l - v₀ ∈ fracMult σ α ℓ)
    (hN : (intLattice ι).relIndex (fracMult σ α ℓ) ≠ 0) (x : ℤ) (m : ι → ℕ)
    (u : Fin (L₀ + 1) × {l // l ∈ 𝓛}) : K :=
  algebraMap ℚ K (polyPart H hH L₀ S (m j₀) u.1 x *
      binomPart b j₀ (kInt (h𝓛 u.2.1 u.2.2) hN) m) *
    expVec σ α ℓ v₀ 𝓛 h𝓛 x u.2

end Matveev
