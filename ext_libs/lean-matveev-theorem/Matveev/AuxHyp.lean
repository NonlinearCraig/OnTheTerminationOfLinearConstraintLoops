module

public import Matveev.ExtrapFun
public import Matveev.JetBound

/-!
# The hypotheses of the estimates of §17 (`AuxSetup.Hyp`)

Blueprint M6c4e, item 3. `AuxSetup.Hyp A a` bundles the facts about the data of `A` that the
bounds of §17 use, for the numbers `a_j` ([M]'s `A_j`):
* the parameters match the field: `D = [K : ℚ]`, `n = |ι|`, `N = [𝓜ₙ : ℤⁿ]`;
* `a_j ≥ max(logHeight₁ α_j, |ℓ_j|)`, `a_j > 0`, and the two size conditions of Lemma 15.1;
* `|b_j|a_j ≤ B a_{j₀}`;
* `𝓛₀ ⊆ 𝒲₀` ((10.2), (10.3)): `|l_j| ≤ L/(2a_j)` and `|l·ℓ| ≤ L/η`, with `v₀ ∈ 𝓛₀`.

Then for every `s` (`kInt_le`, `binom_jet`): the coordinates `k = N(2^{−s}l − w_s)` satisfy
`|k_j| ≤ NL/(2a_j) + ½`, and the binomial part of the jets is `≤ 0.01e^G`.
-/

@[expose] public section

open Real Finset

namespace Matveev

namespace AuxSetup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (A : AuxSetup K ι)

/-- The hypotheses of the estimates of §17 (see the module docstring). -/
structure Hyp (a : ι → ℝ) : Prop where
  hD : A.P.D = Module.finrank ℚ K
  hn : A.P.n = Fintype.card ι
  hNdef : A.P.N = (intLattice ι).relIndex A.lat
  hα : ∀ j, A.α j ≠ 0
  ha : ∀ j, 0 < a j
  hah : ∀ j, Height.logHeight₁ (A.α j) ≤ a j
  haℓ : ∀ j, ‖A.ℓ j‖ ≤ a j
  ha53 : ∀ j, 1 / a j ≤ 1.5 * A.P.D * log (exp 1 * A.P.D)
  ha600 : ∀ j, 600 * a j ≤ A.P.N * A.P.L
  hbB : ∀ j, |(A.b j : ℝ)| * a j ≤ A.P.B * a A.j₀
  hbox : ∀ l ∈ A.L₀, ∀ j, |l j| ≤ A.P.L / (2 * a j)
  hW0 : ∀ l ∈ A.L₀, ‖A.dot l‖ ≤ A.P.L / A.P.eta
  hv₀ : A.v₀ ∈ A.L₀

variable {A} {a : ι → ℝ}

/-- `|k_j| ≤ NL/(2a_j) + ½` for `k = N(2^{−s}l − w_s)`. -/
lemma Hyp.kInt_le (hA : A.Hyp a) (s : ℕ) (u : {l // l ∈ A.L₀}) (h : A.inLs s u) (j : ι) :
    |((kInt (l := ((2 : ℝ) ^ s)⁻¹ • u.1) (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀) h A.hN j : ℤ) : ℝ)| ≤
      A.P.N * A.P.L / (2 * a j) + 1 / 2 := by
  have hs := kInt_spec (l := ((2 : ℝ) ^ s)⁻¹ • u.1) (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀) h A.hN j
  have hNpos : 0 < (intLattice ι).relIndex A.lat := Nat.pos_of_ne_zero A.hN
  have hR0 : (0 : ℝ) < (intLattice ι).relIndex A.lat := by exact_mod_cast hNpos
  rw [← hs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have hw := abs_shift_le hNpos (((2 : ℝ) ^ s)⁻¹ • A.v₀) j
  have h2 : ((2 : ℝ) ^ s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have h20 : 0 ≤ ((2 : ℝ) ^ s)⁻¹ := by positivity
  have hl : |(((2 : ℝ) ^ s)⁻¹ • u.1) j| ≤ A.P.L / (2 * a j) := by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg h20]
    have hb := hA.hbox u.1 u.2 j
    have h0 : 0 ≤ |u.1 j| := abs_nonneg _
    nlinarith
  calc ((intLattice ι).relIndex A.lat : ℝ) *
        |(((2 : ℝ) ^ s)⁻¹ • u.1) j - shift ((intLattice ι).relIndex A.lat)
          (((2 : ℝ) ^ s)⁻¹ • A.v₀) j|
      ≤ ((intLattice ι).relIndex A.lat : ℝ) *
        (|(((2 : ℝ) ^ s)⁻¹ • u.1) j| + |shift ((intLattice ι).relIndex A.lat)
          (((2 : ℝ) ^ s)⁻¹ • A.v₀) j|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) hR0.le
    _ ≤ ((intLattice ι).relIndex A.lat : ℝ) *
        (A.P.L / (2 * a j) + 1 / (2 * ((intLattice ι).relIndex A.lat : ℝ))) := by
        gcongr
    _ = ((intLattice ι).relIndex A.lat : ℝ) * A.P.L / (2 * a j) + 1 / 2 := by
        field_simp
    _ = A.P.N * A.P.L / (2 * a j) + 1 / 2 := by rw [hA.hNdef]

/-- **The binomial part of the jets, for every `s`**: `d₀(m₀)(x^t/t!)|Δ(Nχ̃(λ − w), m̃)| ≤
0.01e^G` for `m₀ + ‖m̃‖ + t ≤ M₀` and `0 ≤ x ≤ (n − 1)L(1 + B)`. -/
theorem Hyp.binom_jet (hA : A.Hyp a) (s : ℕ) (m : ι → ℕ) (t : ℕ)
    (hm : ∑ j, m j + t ≤ A.P.M0) (u : {l // l ∈ A.L₀}) (h : A.inLs s u) {x : ℝ}
    (hx0 : 0 ≤ x) (hx : x ≤ ((A.P.n : ℝ) - 1) * (A.P.L * (1 + A.P.B))) :
    (d0 A.P.H A.hP.one_le_H (m A.j₀) A.P.L0 : ℝ) * (x ^ t / t.factorial) *
      |((binomPart A.b A.j₀ (kInt (l := ((2 : ℝ) ^ s)⁻¹ • u.1)
          (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀) h A.hN) m : ℚ) : ℝ)| ≤ 0.01 * exp A.P.G := by
  classical
  set k := kInt (l := ((2 : ℝ) ^ s)⁻¹ • u.1) (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀) h A.hN with hkdef
  have hkI : ∀ j, |((k j : ℤ) : ℝ)| ≤ A.P.N * A.P.L / (2 * a j) + 1 / 2 :=
    fun j ↦ hA.kInt_le s u h j
  have hyb := fun j ↦ A.hP.y_bound hA.ha hA.ha53 hA.ha600 hA.hbB hkI j
  set J := {j // j ∈ (univ : Finset ι).erase A.j₀}
  have hbp : binomPart A.b A.j₀ k m =
      ∏ j : J, (mBinom ℚ (m j)).eval (((A.b A.j₀ * k j - A.b j * k A.j₀ : ℤ)) : ℚ) := by
    rw [binomPart, ← prod_coe_sort]
  have hmJ : m A.j₀ + ∑ j : J, m j + t ≤ A.P.M0 := by
    rw [sum_coe_sort ((univ : Finset ι).erase A.j₀) m, add_comm (m A.j₀),
      sum_erase_add _ _ (mem_univ A.j₀)]
    exact hm
  have hcardJ : (Fintype.card J : ℝ) = (A.P.n : ℝ) - 1 := by
    rw [Fintype.card_coe, card_erase_of_mem (mem_univ _), card_univ, hA.hn]
    have : 1 ≤ Fintype.card ι := by have := A.hP.hn; rw [hA.hn] at this; omega
    push_cast [this]; ring
  have hyJ : ∑ j : J, |((A.b A.j₀ * k j - A.b j * k A.j₀ : ℤ) : ℝ)| ≤
      ((A.P.n : ℝ) - 1) * (A.P.Wq * A.P.L * (1 + 1 / 600)) := by
    calc _ ≤ ∑ _j : J, A.P.Wq * A.P.L * (1 + 1 / 600) := sum_le_sum fun j _ ↦ hyb j
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, hcardJ]
  have hB1 := A.hP.binom_jet_bound A.hP.one_le_H (m A.j₀) (fun j : J ↦ m j) t hmJ
    (fun j : J ↦ A.b A.j₀ * k j - A.b j * k A.j₀) hyJ hx0 hx
  rw [hbp]; push_cast at hB1 ⊢; exact hB1

end AuxSetup

end Matveev
