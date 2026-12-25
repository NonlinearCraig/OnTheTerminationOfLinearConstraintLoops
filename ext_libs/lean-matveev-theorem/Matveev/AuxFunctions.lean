module

public import Matveev.InitialAux
public import Matveev.Lemma31
public import Matveev.JetCalc
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# The auxiliary functions for general `s` ([M] §§9, 17)

Blueprint M6c4c, item 2. `AuxSetup` bundles the fixed data of the irreducible case: the
parameters `P`, the field data `σ, α, ℓ`, the coefficients `b` with the distinguished index `j₀`
([M]'s `n`), the set `𝓛₀ ∋ v₀`, and the coefficients `p(l₀, l)` of the auxiliary function (from
`Valid.initial_aux`).

For `s ≤ S` the multipowers are `L_s = 2^{−s}𝓛₀ ∩ (𝓜ₙ + v_s)`. The coefficient of `2^{−s}l`
is `p(l₀, l)` ([M] §9: "this enables us to avoid renumbering the `p(l')`"). We sum over all
`(l₀, l) ∈ [0, L₀] × 𝓛₀` and keep the terms with `λ = 2^{−s}(l − v₀) ∈ 𝓜ₙ` (`inLs`).
* `phiS s x m ∈ K`: [M]'s `Φ_s(x, m̃')` (9.8)–(9.9), for `x ∈ ℤ`. It has the binomial
  differential part `Δ(Nχ̃(λ − w), m̃)`, the polynomial part `d₀ Δ^{[m₀]}(2^{S−s}x, l₀, H)` and the
  exponential part `ᾱ^{xλ}`. For `s = 0` it is the sum of `Valid.initial_aux` (`phiS_zero`).
* `beta λ = Σ_j λ_jℓ_j − λ_{j₀}Λ/b_{j₀}`: the exponent after the substitution (9.4), with
  `Λ = Σ_j b_jℓ_j`. Note `b_{j₀}·beta λ = Σ_{j≠j₀} χ̃_j(λ)ℓ_j`.
-/

@[expose] public section

open Real Finset Height

namespace Matveev

set_option maxHeartbeats 1000000 in -- the structure with dependent fields elaborates slowly
/-- The fixed data of the irreducible case (see the module docstring). -/
structure AuxSetup (K : Type*) [Field K] [NumberField K] (ι : Type*) [Fintype ι]
    [DecidableEq ι] where
  P : MData
  hP : P.Valid
  σ : K →+* ℂ
  α : ι → K
  ℓ : ι → ℂ
  hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)
  hN : (intLattice ι).relIndex (fracMult σ α ℓ) ≠ 0
  b : ι → ℤ
  j₀ : ι
  hb : b j₀ ≠ 0
  v₀ : ι → ℝ
  L₀ : Finset (ι → ℝ)
  hL₀ : ∀ l ∈ L₀, l - v₀ ∈ fracMult σ α ℓ
  p : Fin (P.L0 + 1) × {l // l ∈ L₀} → K

namespace AuxSetup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (A : AuxSetup K ι)

/-- The lattice `𝓜ₙ`. -/
abbrev lat : AddSubgroup (ι → ℝ) := fracMult A.σ A.α A.ℓ

/-- `λ = 2^{−s}l − v_s`, `v_s = 2^{−s}v₀`. -/
noncomputable def lam (s : ℕ) (l : {l // l ∈ A.L₀}) : ι → ℝ :=
  ((2 : ℝ) ^ s)⁻¹ • l.1 - ((2 : ℝ) ^ s)⁻¹ • A.v₀

/-- `2^{−s}l ∈ L_s`, i.e. `λ ∈ 𝓜ₙ`. -/
def inLs (s : ℕ) (l : {l // l ∈ A.L₀}) : Prop := A.lam s l ∈ A.lat

/-- `Λ = Σ_j b_jℓ_j`. -/
noncomputable def Lam : ℂ := ∑ j, (A.b j : ℂ) * A.ℓ j

/-- `λ·ℓ = Σ_j λ_jℓ_j`. -/
noncomputable def dot (t : ι → ℝ) : ℂ := ∑ j, (t j : ℂ) * A.ℓ j

/-- The substituted exponent `β(λ) = λ·ℓ − λ_{j₀}Λ/b_{j₀}` of (9.4). -/
noncomputable def beta (t : ι → ℝ) : ℂ := A.dot t - (t j₀ : ℂ) * A.Lam / A.b A.j₀
  where j₀ := A.j₀

/-- The coefficient of `p(l₀, l)` in `Φ_s(x, m)` (zero unless `2^{−s}l ∈ L_s`). -/
noncomputable def coeffS (s : ℕ) (x : ℤ) (m : ι → ℕ) (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) :
    K := by
  classical
  exact if h : A.inLs s u.2 then
    algebraMap ℚ K (polyPart A.P.H A.hP.one_le_H A.P.L0 (A.P.S - s) (m A.j₀) u.1 x *
        binomPart A.b A.j₀ (kInt (l := ((2 : ℝ) ^ s)⁻¹ • u.2.1)
          (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀) h A.hN) m) *
      expPart A.σ A.α A.ℓ (AddSubgroup.zsmul_mem _ h x)
  else 0

/-- **`Φ_s(x, m̃')`** ([M] (9.8)–(9.9)), for `x ∈ ℤ`. -/
noncomputable def phiS (s : ℕ) (x : ℤ) (m : ι → ℕ) : K :=
  ∑ u, A.coeffS s x m u * A.p u

lemma lam_zero (l : {l // l ∈ A.L₀}) : A.lam 0 l = l.1 - A.v₀ := by simp [lam]

lemma inLs_zero (l : {l // l ∈ A.L₀}) : A.inLs 0 l := by
  rw [inLs, lam_zero]; exact A.hL₀ l.1 l.2

/-- `Φ₀(x, m)` is the sum of `Valid.initial_aux`: so `initial_aux` gives the base case of the
induction. -/
lemma phiS_zero (x : ℤ) (m : ι → ℕ) :
    A.phiS 0 x m = ∑ u, coeff A.P.H A.hP.one_le_H A.P.L0 A.P.S A.b A.j₀ A.v₀ A.L₀ A.hL₀ A.hN x m u *
      A.p u := by
  unfold phiS
  refine sum_congr rfl fun u _ ↦ ?_
  congr 1
  unfold coeffS coeff
  simp only [A.inLs_zero u.2, ↓reduceDIte]
  have e1 : ((2 : ℝ) ^ 0)⁻¹ • u.2.1 = u.2.1 := by simp
  have e2 : ((2 : ℝ) ^ 0)⁻¹ • A.v₀ = A.v₀ := by simp
  have hk : kInt (l := ((2 : ℝ) ^ 0)⁻¹ • u.2.1) (v₀ := ((2 : ℝ) ^ 0)⁻¹ • A.v₀)
      (A.inLs_zero u.2) A.hN = kInt (A.hL₀ u.2.1 u.2.2) A.hN :=
    kInt_congr e1 e2 _ _ A.hN
  have he : expPart A.σ A.α A.ℓ (AddSubgroup.zsmul_mem _ (A.inLs_zero u.2) x) =
      expVec A.σ A.α A.ℓ A.v₀ A.L₀ A.hL₀ x u.2 := by
    unfold expVec
    exact expPart_congr (by rw [show A.lam 0 u.2 = u.2.1 - A.v₀ from A.lam_zero u.2]) _ _
  rw [hk, he]
  rfl

/-! ### The complex functions -/

/-- The term of `u = (l₀, l)` in the complex functions, with exponential factor `E`:
`σ(p(l₀, l)) d₀(m₀) Δ^{[m₀]}(2^{S−s}z, l₀, H) Δ(Nχ̃(λ − w), m̃) E` (zero unless `2^{−s}l ∈ L_s`). -/
noncomputable def term (s : ℕ) (m : ι → ℕ) (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) (z E : ℂ) :
    ℂ := by
  classical
  exact if h : A.inLs s u.2 then
    A.σ (A.p u) * (d0 A.P.H A.hP.one_le_H (m A.j₀) A.P.L0 : ℂ) *
      (Polynomial.hasseDeriv (m A.j₀) (genBinom ℂ A.P.H u.1)).eval ((2 : ℂ) ^ (A.P.S - s) * z) *
      ((binomPart A.b A.j₀ (kInt (l := ((2 : ℝ) ^ s)⁻¹ • u.2.1)
          (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀) h A.hN) m : ℚ) : ℂ) * E
  else 0

/-- The function with the true exponentials, `z ↦ Σ_u term(z, e^{z λ·ℓ})`. Its values at
integers are `σ(Φ_s(x, m))` (`sigma_phiS`). -/
noncomputable def strue (s : ℕ) (m : ι → ℕ) (z : ℂ) : ℂ :=
  ∑ u, A.term s m u z (Complex.exp (z * A.dot (A.lam s u.2)))

/-- **The substituted function** `Ψ_s(z, m)` ((9.10)): `z ↦ Σ_u term(z, e^{zβ(λ)})`. -/
noncomputable def psi (s : ℕ) (m : ι → ℕ) (z : ℂ) : ℂ :=
  ∑ u, A.term s m u z (Complex.exp (z * A.beta (A.lam s u.2)))

/-- **`σ(Φ_s(x, m)) = Σ_u term(x, e^{x λ·ℓ})`** for `x ∈ ℤ`. -/
lemma sigma_phiS (s : ℕ) (x : ℤ) (m : ι → ℕ) : A.σ (A.phiS s x m) = A.strue s m x := by
  classical
  unfold phiS strue
  rw [map_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  unfold coeffS term
  by_cases h : A.inLs s u.2
  · simp only [h, ↓reduceDIte, map_mul]
    rw [← expPart_exp]
    have hpoly : ((polyPart A.P.H A.hP.one_le_H A.P.L0 (A.P.S - s) (m A.j₀) u.1 x : ℚ) : ℂ) =
        (d0 A.P.H A.hP.one_le_H (m A.j₀) A.P.L0 : ℂ) *
          (Polynomial.hasseDeriv (m A.j₀) (genBinom ℂ A.P.H u.1)).eval
            ((2 : ℂ) ^ (A.P.S - s) * (x : ℂ)) := by
      rw [polyPart]; push_cast; rw [hasse_genBinom_cast]; push_cast; ring_nf
    have hexp : Complex.exp (∑ j, (((x • A.lam s u.2) j : ℝ) : ℂ) * A.ℓ j) =
        Complex.exp ((x : ℂ) * A.dot (A.lam s u.2)) := by
      congr 1
      unfold dot
      rw [mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      simp [Pi.smul_apply, zsmul_eq_mul]; ring
    have hσ : ∀ q : ℚ, A.σ (algebraMap ℚ K q) = (q : ℂ) := fun q ↦ by
      rw [eq_ratCast (algebraMap ℚ K) q, map_ratCast]
    rw [hσ, hσ, hpoly, hexp]
    ring
  · simp [h]

/-! ### The identities for Lemma 3.1 -/

/-- `χ̃_j(t) = b_{j₀}t_j − b_jt_{j₀}`. -/
def chiT (t : ι → ℝ) (j : ι) : ℝ := A.b A.j₀ * t j - A.b j * t A.j₀

/-- The indices `j ≠ j₀`. -/
abbrev Jdx := {j // j ∈ (univ : Finset ι).erase A.j₀}

lemma chiT_add (t t' : ι → ℝ) (j : ι) : A.chiT (t + t') j = A.chiT t j + A.chiT t' j := by
  unfold chiT; simp only [Pi.add_apply]; ring

/-- `β(t) = (1/b_{j₀}) Σ_{j≠j₀} χ̃_j(t)ℓ_j`. -/
lemma beta_eq (t : ι → ℝ) :
    A.beta t = ∑ j : A.Jdx, ((A.chiT t j : ℝ) : ℂ) * A.ℓ j / A.b A.j₀ := by
  have hb : (A.b A.j₀ : ℂ) ≠ 0 := by exact_mod_cast A.hb
  have e1 : A.beta t = ∑ j, ((A.chiT t j : ℝ) : ℂ) * A.ℓ j / A.b A.j₀ := by
    unfold beta beta.j₀ dot Lam chiT
    rw [mul_sum, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    push_cast
    field_simp
  rw [e1, ← add_sum_erase _ _ (mem_univ A.j₀), ← sum_coe_sort ((univ : Finset ι).erase A.j₀)]
  have : A.chiT t A.j₀ = 0 := by unfold chiT; ring
  rw [this]; simp

/-- The binomial part in the form of Lemma 3.1: `Δ(Nχ̃(l_s − w), m̃) = ∏_{j≠j₀} Δ(N(y_j − w_j), m_j)`
with `y = χ̃(λ)` and the shift `w_j = −χ̃_j(v_s − w_s)`, independent of `l`. -/
lemma binomPart_eq (s : ℕ) (l : {l // l ∈ A.L₀}) (h : A.inLs s l) (m : ι → ℕ) :
    ((binomPart A.b A.j₀ (kInt (l := ((2 : ℝ) ^ s)⁻¹ • l.1) (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀)
        h A.hN) m : ℚ) : ℂ) =
      ∏ j : A.Jdx, (mBinom ℂ (m j)).eval
        (((intLattice ι).relIndex A.lat : ℂ) * (((A.chiT (A.lam s l) j : ℝ) : ℂ) -
          -((A.chiT (((2 : ℝ) ^ s)⁻¹ • A.v₀ -
            shift ((intLattice ι).relIndex A.lat) (((2 : ℝ) ^ s)⁻¹ • A.v₀)) j : ℝ) : ℂ))) := by
  have hk : ∀ j, ((kInt (l := ((2 : ℝ) ^ s)⁻¹ • l.1) (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀)
      h A.hN j : ℤ) : ℝ) = ((intLattice ι).relIndex A.lat : ℝ) *
        ((((2 : ℝ) ^ s)⁻¹ • l.1) j - shift ((intLattice ι).relIndex A.lat)
          (((2 : ℝ) ^ s)⁻¹ • A.v₀) j) := fun j ↦
    (kInt_spec (l := ((2 : ℝ) ^ s)⁻¹ • l.1) (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀) h A.hN j).symm
  rw [binomPart, Rat.cast_prod, ← prod_coe_sort]
  refine prod_congr rfl fun j _ ↦ ?_
  have hcast : ∀ (q : Polynomial ℚ) (r : ℚ), ((q.eval r : ℚ) : ℂ) = (q.map (algebraMap ℚ ℂ)).eval (r : ℂ) :=
    fun q r ↦ by rw [Polynomial.eval_map]; exact (Polynomial.eval₂_at_apply (p := q) (algebraMap ℚ ℂ) r).symm
  rw [hcast, map_mBinom]
  congr 1
  have hr : (((A.b A.j₀ * kInt (l := ((2 : ℝ) ^ s)⁻¹ • l.1) (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀)
        h A.hN j - A.b j * kInt (l := ((2 : ℝ) ^ s)⁻¹ • l.1) (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀)
        h A.hN A.j₀ : ℤ)) : ℝ) =
      ((intLattice ι).relIndex A.lat : ℝ) * (A.chiT (A.lam s l) j -
        -A.chiT (((2 : ℝ) ^ s)⁻¹ • A.v₀ -
          shift ((intLattice ι).relIndex A.lat) (((2 : ℝ) ^ s)⁻¹ • A.v₀)) j) := by
    push_cast
    rw [hk, hk]
    have hlam : A.lam s l = ((2 : ℝ) ^ s)⁻¹ • l.1 - ((2 : ℝ) ^ s)⁻¹ • A.v₀ := rfl
    rw [hlam]
    unfold chiT
    simp only [Pi.sub_apply]
    ring
  have hc : ∀ z : ℤ, (((z : ℚ)) : ℂ) = (((z : ℝ)) : ℂ) := fun z ↦ by push_cast; rfl
  rw [hc, hr]
  push_cast
  ring

/-! ### The jets of `Ψ_s` -/

/-- The constant factor `σ(p(u)) d₀(m₀) Δ(Nχ̃(l_s − w), m̃)` of the term of `u`. -/
noncomputable def Kc (s : ℕ) (m : ι → ℕ) (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) : ℂ := by
  classical
  exact if h : A.inLs s u.2 then
    A.σ (A.p u) * (d0 A.P.H A.hP.one_le_H (m A.j₀) A.P.L0 : ℂ) *
      ((binomPart A.b A.j₀ (kInt (l := ((2 : ℝ) ^ s)⁻¹ • u.2.1)
          (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀) h A.hN) m : ℚ) : ℂ)
  else 0

/-- The polynomial part `Δ^{[m₀]}(·, l₀, H)`. -/
noncomputable def qpol (m : ι → ℕ) (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) : Polynomial ℂ :=
  Polynomial.hasseDeriv (m A.j₀) (genBinom ℂ A.P.H u.1)

lemma term_eq (s : ℕ) (m : ι → ℕ) (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) (z E : ℂ) :
    A.term s m u z E = A.Kc s m u * ((A.qpol m u).eval ((2 : ℂ) ^ (A.P.S - s) * z) * E) := by
  classical
  unfold term Kc qpol
  by_cases h : A.inLs s u.2
  · simp only [h, ↓reduceDIte]; ring
  · simp [h]

/-- **The jets of `Ψ_s`** (17.6):
`(1/τ!)Ψ_s^{(τ)}(x) = Σ_u K_u Σ_{i≤τ} c^i Δ^{[i]}q_u(cx) β_u^{τ−i}/(τ−i)! e^{β_u x}`, `c = 2^{S−s}`. -/
lemma jet_psi (s : ℕ) (m : ι → ℕ) (x : ℂ) (τ : ℕ) :
    iteratedDeriv τ (A.psi s m) x / τ.factorial =
      ∑ u, A.Kc s m u * ∑ i ∈ range (τ + 1), ((2 : ℂ) ^ (A.P.S - s)) ^ i *
        (Polynomial.hasseDeriv i (A.qpol m u)).eval ((2 : ℂ) ^ (A.P.S - s) * x) *
        (A.beta (A.lam s u.2) ^ (τ - i) / (τ - i).factorial) *
        Complex.exp (A.beta (A.lam s u.2) * x) := by
  set c : ℂ := (2 : ℂ) ^ (A.P.S - s)
  have hpsi : A.psi s m = fun z ↦ ∑ u, A.Kc s m u *
      ((A.qpol m u).eval (c * z) * Complex.exp (A.beta (A.lam s u.2) * z)) := by
    funext z
    unfold psi
    refine sum_congr rfl fun u _ ↦ ?_
    rw [term_eq, mul_comm z]
  have hcd : ∀ u, ContDiffAt ℂ τ (fun z ↦ A.Kc s m u *
      ((A.qpol m u).eval (c * z) * Complex.exp (A.beta (A.lam s u.2) * z))) x := by
    intro u
    have hd : Differentiable ℂ (fun z ↦ A.Kc s m u *
        ((A.qpol m u).eval (c * z) * Complex.exp (A.beta (A.lam s u.2) * z))) := fun z ↦
      ((((A.qpol m u).differentiableAt).comp z (differentiableAt_id.const_mul c)).mul
        (differentiableAt_id.const_mul _).cexp).const_mul _
    exact hd.contDiff.contDiffAt
  rw [hpsi, iteratedDeriv_fun_sum fun u _ ↦ hcd u, sum_div]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [iteratedDeriv_const_mul_field, mul_div_assoc, jet_poly_exp]

/-! ### The true-exponential jets vanish -/

end AuxSetup

/-- The multinomial theorem divided by `n!`, over `ℂ`. -/
lemma sum_piAntidiag_prod_div_C {J : Type*} [Fintype J] [DecidableEq J] (a : J → ℂ) (n : ℕ) :
    ∑ t ∈ piAntidiag univ n, ∏ j, a j ^ t j / (t j).factorial =
      (∑ j, a j) ^ n / n.factorial := by
  rw [sum_pow_eq_sum_piAntidiag, sum_div]
  refine sum_congr rfl fun t ht ↦ ?_
  have hsum : ∑ j, t j = n := (mem_piAntidiag.mp ht).1
  have hspec := Nat.multinomial_spec univ t
  rw [hsum] at hspec
  have hf : (∏ j, ((t j).factorial : ℂ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ ↦ by exact_mod_cast (Nat.factorial_pos _).ne'
  have hn : (n.factorial : ℂ) = (∏ j, ((t j).factorial : ℂ)) * Nat.multinomial univ t := by
    exact_mod_cast hspec.symm
  have hmu : (Nat.multinomial univ t : ℂ) ≠ 0 := by exact_mod_cast (Nat.multinomial_pos _ _).ne'
  rw [hn, prod_div_distrib]
  field_simp

namespace AuxSetup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (A : AuxSetup K ι)

/-- The multi-index `(m₀, m̃)` on `ι` from `m₀` and `m̃` on the indices `j ≠ j₀`. -/
def joinIdx (m₀ : ℕ) (mt : A.Jdx → ℕ) (j : ι) : ℕ := by
  classical
  exact if h : j ∈ (univ : Finset ι).erase A.j₀ then mt ⟨j, h⟩ else m₀

lemma joinIdx_j₀ (m₀ : ℕ) (mt : A.Jdx → ℕ) : A.joinIdx m₀ mt A.j₀ = m₀ := by
  simp [joinIdx]

lemma joinIdx_ne (m₀ : ℕ) (mt : A.Jdx → ℕ) (j : A.Jdx) : A.joinIdx m₀ mt j = mt j := by
  simp [joinIdx, j.2]

lemma sum_joinIdx (m₀ : ℕ) (mt : A.Jdx → ℕ) : ∑ j, A.joinIdx m₀ mt j = m₀ + ∑ j, mt j := by
  rw [← add_sum_erase _ _ (mem_univ A.j₀), joinIdx_j₀, ← sum_coe_sort ((univ : Finset ι).erase A.j₀)]
  congr 1
  exact sum_congr rfl fun j _ ↦ A.joinIdx_ne m₀ mt j

lemma sum_eq_j₀_add (m : ι → ℕ) : ∑ j, m j = m A.j₀ + ∑ j : A.Jdx, m j := by
  rw [← add_sum_erase _ _ (mem_univ A.j₀), ← sum_coe_sort ((univ : Finset ι).erase A.j₀)]

/-- The common coefficient `σ(p(u)) d₀(m₀) Δ^{[m₀]}(cx) e^{x λ·ℓ}` (zero off `L_s`). -/
noncomputable def coefT (s : ℕ) (m : ι → ℕ) (x : ℂ) (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) :
    ℂ := by
  classical
  exact if A.inLs s u.2 then
    A.σ (A.p u) * (d0 A.P.H A.hP.one_le_H (m A.j₀) A.P.L0 : ℂ) *
      (A.qpol m u).eval ((2 : ℂ) ^ (A.P.S - s) * x) * Complex.exp (x * A.dot (A.lam s u.2))
  else 0

/-- `y_u = χ̃(λ_u)` and the shift `w`. -/
noncomputable def yv (s : ℕ) (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) (j : A.Jdx) : ℂ :=
  ((A.chiT (A.lam s u.2) j : ℝ) : ℂ)

noncomputable def wv (s : ℕ) (j : A.Jdx) : ℂ :=
  -((A.chiT (((2 : ℝ) ^ s)⁻¹ • A.v₀ -
    shift ((intLattice ι).relIndex A.lat) (((2 : ℝ) ^ s)⁻¹ • A.v₀)) j : ℝ) : ℂ)

/-- `K_u q_u(cx) E = coefT_u · ∏_{j≠j₀} Δ(N(y_{u,j} − w_j), m_j) · E/e^{xλ·ℓ}`, in the case
`E = e^{xλ·ℓ}`: the term of `strue`. -/
lemma Kc_mul_eq (s : ℕ) (m : ι → ℕ) (x : ℂ) (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) (F : ℂ) :
    A.Kc s m u * (A.qpol m u).eval ((2 : ℂ) ^ (A.P.S - s) * x) * F *
        Complex.exp (x * A.dot (A.lam s u.2)) =
      A.coefT s m x u * (∏ j : A.Jdx, (mBinom ℂ (m j)).eval
        (((intLattice ι).relIndex A.lat : ℂ) * (A.yv s u j - A.wv s j))) * F := by
  classical
  unfold Kc coefT
  by_cases h : A.inLs s u.2
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    rw [binomPart_eq A s u.2 h m]
    unfold yv wv
    ring
  · simp [h]

/-- **Core of `J₂ = 0`**: if `Φ_s(x, m') = 0` for all `‖m'‖ ≤ M`, and `‖m‖ + t ≤ M`, then
`Σ_u K_u q_u(cx) β_u^t/t! e^{x λ_u·ℓ} = 0` (the jets of `Ψ_s` with the true exponentials). -/
theorem core_vanish (s : ℕ) (x : ℤ) (M : ℕ) (hΦ : ∀ m' : ι → ℕ, ∑ j, m' j ≤ M → A.phiS s x m' = 0)
    (m : ι → ℕ) (t : ℕ) (hmt : ∑ j, m j + t ≤ M) :
    ∑ u, A.Kc s m u * (A.qpol m u).eval ((2 : ℂ) ^ (A.P.S - s) * x) *
        (A.beta (A.lam s u.2) ^ t / t.factorial) * Complex.exp ((x : ℂ) * A.dot (A.lam s u.2)) =
      0 := by
  classical
  set N : ℂ := ((intLattice ι).relIndex A.lat : ℂ)
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr A.hN
  have hb : (A.b A.j₀ : ℂ) ≠ 0 := by exact_mod_cast A.hb
  -- the binomial equations, for the multi-indices with `j₀`-coordinate `m j₀`
  have hbin : ∀ mt : A.Jdx → ℕ, ∑ j, mt j ≤ M - m A.j₀ →
      ∑ u, A.coefT s m x u * ∏ j : A.Jdx, (mBinom ℂ (mt j)).eval (N * (A.yv s u j - A.wv s j)) =
        0 := by
    intro mt hmt'
    set m' := A.joinIdx (m A.j₀) mt with hm'def
    have hj : m' A.j₀ = m A.j₀ := A.joinIdx_j₀ _ _
    have hm' : ∑ j, m' j ≤ M := by
      rw [A.sum_joinIdx]; have := A.sum_eq_j₀_add m; omega
    have h0 := congrArg A.σ (hΦ m' hm')
    rw [map_zero, sigma_phiS] at h0
    rw [← h0]
    unfold strue
    refine sum_congr rfl fun u _ ↦ ?_
    have hq : A.qpol m' u = A.qpol m u := by unfold qpol; rw [hj]
    have hc : A.coefT s m' (x : ℂ) u = A.coefT s m x u := by
      unfold coefT; rw [hq, hj]
    rw [term_eq]
    have := A.Kc_mul_eq s m' (x : ℂ) u 1
    rw [hq, mul_one, mul_one, hc] at this
    rw [← mul_assoc, hq, this]
    refine congrArg _ (prod_congr rfl fun j _ ↦ ?_)
    rw [hm'def, A.joinIdx_ne]
  -- expand `β^t/t!` by the multinomial theorem
  have hβ : ∀ u, A.beta (A.lam s u.2) ^ t / t.factorial =
      ∑ τt ∈ piAntidiag (univ : Finset A.Jdx) t,
        ∏ j : A.Jdx, (A.yv s u j * A.ℓ j / A.b A.j₀) ^ τt j / (τt j).factorial := by
    intro u
    rw [beta_eq, ← sum_piAntidiag_prod_div_C]
    rfl
  have hstep : ∀ u, A.Kc s m u * (A.qpol m u).eval ((2 : ℂ) ^ (A.P.S - s) * x) *
      (A.beta (A.lam s u.2) ^ t / t.factorial) * Complex.exp ((x : ℂ) * A.dot (A.lam s u.2)) =
      ∑ τt ∈ piAntidiag (univ : Finset A.Jdx) t, A.coefT s m x u *
        ∏ j : A.Jdx, ((mBinom ℂ (m j)).eval (N * (A.yv s u j - A.wv s j)) *
          ((A.yv s u j * A.ℓ j / A.b A.j₀) ^ τt j / (τt j).factorial)) := by
    intro u
    rw [A.Kc_mul_eq s m (x : ℂ) u, hβ, mul_sum]
    refine sum_congr rfl fun τt _ ↦ ?_
    rw [prod_mul_distrib]; ring
  simp_rw [hstep]
  rw [sum_comm]
  refine sum_eq_zero fun τt hτt ↦ ?_
  have hτsum : ∑ j, τt j = t := (mem_piAntidiag.mp hτt).1
  -- apply Lemma 3.1 with `r_j = Δ(N(Y − w_j), m_j) (Yℓ_j/b)^{τ_j}/τ_j!`
  set r : A.Jdx → Polynomial ℂ := fun j ↦
    (mBinom ℂ (m j)).comp (Polynomial.C N * (Polynomial.X - Polynomial.C (A.wv s j))) *
      Polynomial.C ((A.ℓ j / A.b A.j₀) ^ τt j / (τt j).factorial) * Polynomial.X ^ τt j
  have hr : ∀ j, (r j).natDegree ≤ m j + τt j := by
    intro j
    refine (Polynomial.natDegree_mul_le).trans ?_
    refine add_le_add ((Polynomial.natDegree_mul_le).trans ?_) (by simp)
    have h1 : ((mBinom ℂ (m j)).comp (Polynomial.C N *
        (Polynomial.X - Polynomial.C (A.wv s j)))).natDegree ≤ m j := by
      rw [Polynomial.natDegree_comp, natDegree_mBinom, natDegree_lin hN, mul_one]
    have h2 := (Polynomial.natDegree_C ((A.ℓ j / A.b A.j₀) ^ τt j / (τt j).factorial)).le
    omega
  have hd : ∑ j : A.Jdx, (m j + τt j) ≤ M - m A.j₀ := by
    rw [sum_add_distrib, hτsum]; have := A.sum_eq_j₀_add m; omega
  have hv := lemma31_vanish_prod hN (A.wv s) (A.coefT s m x) (A.yv s) (M - m A.j₀) hbin r
    (fun j ↦ m j + τt j) hr hd
  rw [← hv]
  refine sum_congr rfl fun u _ ↦ ?_
  congr 1
  refine prod_congr rfl fun j _ ↦ ?_
  simp only [r, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_sub, Polynomial.eval_pow]
  rw [div_pow, mul_pow]
  ring


/-- The binomial part only sees the coordinates `j ≠ j₀`. -/
lemma binomPart_update (b : ι → ℤ) (j₀ : ι) (k : ι → ℤ) (m : ι → ℕ) (a : ℕ) :
    binomPart b j₀ k (Function.update m j₀ a) = binomPart b j₀ k m := by
  unfold binomPart
  refine prod_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (mem_erase.mp hj).1]

lemma Kc_update (s : ℕ) (m : ι → ℕ) (i : ℕ) (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) :
    A.Kc s m u * (d0 A.P.H A.hP.one_le_H (m A.j₀ + i) A.P.L0 : ℂ) =
      A.Kc s (Function.update m A.j₀ (m A.j₀ + i)) u *
        (d0 A.P.H A.hP.one_le_H (m A.j₀) A.P.L0 : ℂ) := by
  classical
  unfold Kc
  by_cases h : A.inLs s u.2
  · simp only [h, ↓reduceDIte, Function.update_self, binomPart_update]
    ring
  · simp [h]

lemma qpol_hasse (m : ι → ℕ) (i : ℕ) (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) :
    Polynomial.hasseDeriv i (A.qpol m u) =
      ((i + m A.j₀).choose i : ℂ) • A.qpol (Function.update m A.j₀ (m A.j₀ + i)) u := by
  unfold qpol
  have h := LinearMap.congr_fun (Polynomial.hasseDeriv_comp (R := ℂ) i (m A.j₀))
    (genBinom ℂ A.P.H u.1)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply] at h
  rw [h, Function.update_self, add_comm i, Nat.cast_smul_eq_nsmul]

/-- **The jets of `Ψ_s` are substitution errors**: if `Φ_s(x, m') = 0` for all `‖m'‖ ≤ M` and
`‖m‖ + τ ≤ M`, then
`(1/τ!)Ψ_s^{(τ)}(x) = Σ_u K_u Σ_{i≤τ} c^i Δ^{[i]}q_u(cx) β_u^{τ−i}/(τ−i)! (e^{β_u x} − e^{x λ_u·ℓ})`. -/
theorem jet_psi_eq_diff (s : ℕ) (x : ℤ) (M : ℕ)
    (hΦ : ∀ m' : ι → ℕ, ∑ j, m' j ≤ M → A.phiS s x m' = 0) (m : ι → ℕ) (τ : ℕ)
    (hmτ : ∑ j, m j + τ ≤ M) :
    iteratedDeriv τ (A.psi s m) x / τ.factorial =
      ∑ u, A.Kc s m u * ∑ i ∈ range (τ + 1), ((2 : ℂ) ^ (A.P.S - s)) ^ i *
        (Polynomial.hasseDeriv i (A.qpol m u)).eval ((2 : ℂ) ^ (A.P.S - s) * x) *
        (A.beta (A.lam s u.2) ^ (τ - i) / (τ - i).factorial) *
        (Complex.exp (A.beta (A.lam s u.2) * x) - Complex.exp ((x : ℂ) * A.dot (A.lam s u.2))) := by
  classical
  rw [A.jet_psi s m x τ]
  -- the true-exponential part is zero
  have hzero : ∑ u, A.Kc s m u * ∑ i ∈ range (τ + 1), ((2 : ℂ) ^ (A.P.S - s)) ^ i *
      (Polynomial.hasseDeriv i (A.qpol m u)).eval ((2 : ℂ) ^ (A.P.S - s) * x) *
      (A.beta (A.lam s u.2) ^ (τ - i) / (τ - i).factorial) *
      Complex.exp ((x : ℂ) * A.dot (A.lam s u.2)) = 0 := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun i hi ↦ ?_
    have hi' : i ≤ τ := Nat.lt_succ_iff.mp (mem_range.mp hi)
    set m'' := Function.update m A.j₀ (m A.j₀ + i)
    have hsum : ∑ j, m'' j = ∑ j, m j + i := by
      rw [sum_update_of_mem (mem_univ A.j₀), sdiff_singleton_eq_erase,
        ← add_sum_erase _ _ (mem_univ A.j₀)]
      ring
    have hd0 : (d0 A.P.H A.hP.one_le_H (m A.j₀ + i) A.P.L0 : ℂ) ≠ 0 := by
      exact_mod_cast (d0_pos _ _ _ _).ne'
    have hcore := A.core_vanish s x M hΦ m'' (τ - i) (by omega)
    -- rewrite each term through `m''`
    have hterm : ∀ u, A.Kc s m u * (((2 : ℂ) ^ (A.P.S - s)) ^ i *
        (Polynomial.hasseDeriv i (A.qpol m u)).eval ((2 : ℂ) ^ (A.P.S - s) * x) *
        (A.beta (A.lam s u.2) ^ (τ - i) / (τ - i).factorial) *
        Complex.exp ((x : ℂ) * A.dot (A.lam s u.2))) =
        (((2 : ℂ) ^ (A.P.S - s)) ^ i * ((i + m A.j₀).choose i : ℂ) *
          (d0 A.P.H A.hP.one_le_H (m A.j₀) A.P.L0 : ℂ) /
          (d0 A.P.H A.hP.one_le_H (m A.j₀ + i) A.P.L0 : ℂ)) *
        (A.Kc s m'' u * (A.qpol m'' u).eval ((2 : ℂ) ^ (A.P.S - s) * x) *
          (A.beta (A.lam s u.2) ^ (τ - i) / (τ - i).factorial) *
          Complex.exp ((x : ℂ) * A.dot (A.lam s u.2))) := by
      intro u
      have hK := A.Kc_update s m i u
      have hKc : A.Kc s m u = A.Kc s m'' u * (d0 A.P.H A.hP.one_le_H (m A.j₀) A.P.L0 : ℂ) /
          (d0 A.P.H A.hP.one_le_H (m A.j₀ + i) A.P.L0 : ℂ) := by
        rw [eq_div_iff hd0]; exact hK
      rw [A.qpol_hasse m i u, Polynomial.eval_smul, smul_eq_mul, hKc]
      ring
    rw [sum_congr rfl fun u _ ↦ hterm u, ← mul_sum, hcore, mul_zero]
  rw [← sub_zero (∑ u, A.Kc s m u * _), ← hzero, ← sum_sub_distrib]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  ring

end AuxSetup

end Matveev
