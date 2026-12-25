module

public import Matveev.ZeroPoints

/-!
# The stalling component and its stabilizer

`docs/blueprint/zero-estimate.md`, Steps 1 and 2. `T_0, T_1, …` are spaces of polynomials such that the translates of `T_j` by
`γ^x`, `x ≤ X_j`, lie in `T_{j+1}`, and `T_{n+1}` vanishes at `1` (so `T_j` vanishes at `γ^z` for `z ≤ X_j + … + X_n`).

* `exists_stall`: for some `1 ≤ r ≤ n + 1` there is a closed irreducible set `C` of codimension `r` on which `T_r` vanishes, and
  closed irreducible sets that pass through the points and on which `T_{r−1}` vanishes have codimension `≥ r`.
* `subset_of_irreducible`: a closed irreducible set `Z` of elements `g` such that `T_{r−1}` vanishes on `gC`, which meets
  `γ^x S`, is contained in it. Here `S` is the stabilizer of `C` (`stab`).
-/

@[expose] public section

open MvPolynomial
open scoped Pointwise

namespace Matveev.Zero

variable {ι : Type*} [Fintype ι]

/-- The data of Step 1. -/
structure Tower (ι : Type*) [Fintype ι] where
  /-- the point -/
  γ : G ι
  /-- the numbers of translations -/
  X : ℕ → ℕ
  /-- the spaces of polynomials -/
  T : ℕ → Submodule ℂ (R ι)
  tr_mem : ∀ j x, x ≤ X j → ∀ f ∈ T j, tr (γ ^ x) f ∈ T (j + 1)
  vanish : ∀ f ∈ T (Fintype.card ι + 1), ev 1 f = 0
  ne_bot : ∃ P ∈ T 0, P ≠ 0

namespace Tower

variable (t : Tower ι)

/-- The remaining points. -/
def rest (j : ℕ) : ℕ := ∑ i ∈ Finset.Ico j (Fintype.card ι + 1), t.X i

lemma rest_succ {j : ℕ} (hj : j < Fintype.card ι + 1) : t.rest j = t.X j + t.rest (j + 1) := by
  unfold rest
  rw [Finset.sum_eq_sum_Ico_succ_bot hj]

/-- The result of Step 1. -/
structure Stall (r : ℕ) (C : Set (G ι)) : Prop where
  one_le : 1 ≤ r
  le : r ≤ Fintype.card ι + 1
  closed : V (I C : Set (R ι)) = C
  prime : (I C).IsPrime
  height : (I C).height = r
  vanish : ∀ f ∈ t.T r, f ∈ I C
  point : ∃ z ≤ t.rest r, t.γ ^ z ∈ C
  low : ∀ q : Ideal (R ι), q.IsPrime → (∀ f ∈ t.T (r - 1), f ∈ q) →
    (∃ z ≤ t.rest (r - 1), q ≤ I {t.γ ^ z}) → (r : ℕ∞) ≤ q.height

/-- **Step 1.** -/
theorem exists_stall : ∃ r C, t.Stall r C := by
  classical
  set P : ℕ → Prop := fun r ↦ 1 ≤ r ∧ ∃ p : Ideal (R ι), p.IsPrime ∧ (∀ f ∈ t.T r, f ∈ p) ∧
    (∃ z ≤ t.rest r, p ≤ I {t.γ ^ z}) ∧ p.height ≤ r with hP
  have hex : P (Fintype.card ι + 1) := by
    refine ⟨by omega, I {t.γ ^ 0}, inferInstance, fun f hf ↦ ?_, ⟨0, Nat.zero_le _, le_rfl⟩, height_le _⟩
    rw [mem_I_singleton, pow_zero]
    exact t.vanish f hf
  have hfind : ∃ r, P r := ⟨_, hex⟩
  have hspec := Nat.find_spec hfind
  have hmin := fun m (h : m < Nat.find hfind) ↦ Nat.find_min hfind h
  have hrn := Nat.find_min' hfind hex
  generalize Nat.find hfind = r at hspec hmin hrn
  obtain ⟨hr1, p, hp, hpT, ⟨z, hz, hpz⟩, hph⟩ := hspec
  have hlow : ∀ q : Ideal (R ι), q.IsPrime → (∀ f ∈ t.T (r - 1), f ∈ q) →
      (∃ z ≤ t.rest (r - 1), q ≤ I {t.γ ^ z}) → (r : ℕ∞) ≤ q.height := by
    intro q hq hqT hqz
    rcases Nat.eq_or_lt_of_le hr1 with h1 | h1
    · -- `r = 1`
      rw [← h1] at hqT ⊢
      obtain ⟨P₀, hP₀, hne⟩ := t.ne_bot
      rw [Nat.cast_one, Order.one_le_iff_ne_zero]
      intro h0
      have hbot := Ideal.height_eq_zero_iff_eq_bot.mp h0
      have := hqT P₀ hP₀
      rw [hbot] at this
      exact hne ((Submodule.mem_bot _).mp this)
    · have hnot := hmin (r - 1) (by omega)
      by_contra hcon
      refine hnot ⟨by omega, q, hq, hqT, hqz, ?_⟩
      rw [not_le] at hcon
      have h2 : q.height < ((r - 1 : ℕ) : ℕ∞) + 1 := by
        refine lt_of_lt_of_eq hcon ?_
        have h3 : r = (r - 1) + 1 := by omega
        conv_lhs => rw [h3, Nat.cast_add, Nat.cast_one]
      exact Order.le_of_lt_add_one h2
  have hIV := I_V hp hpz
  have hmono : ∀ f ∈ t.T (r - 1), f ∈ t.T r := by
    intro f hf
    have h1 := t.tr_mem (r - 1) 0 (Nat.zero_le _) f hf
    rw [pow_zero, tr_one, Nat.sub_add_cancel hr1] at h1
    exact h1
  have hrest : t.rest r ≤ t.rest (r - 1) := by
    have h1 := t.rest_succ (j := r - 1) (by omega)
    rw [Nat.sub_add_cancel hr1] at h1
    omega
  refine ⟨r, V (p : Set (R ι)), hr1, hrn, by rw [hIV], by rw [hIV]; exact hp, ?_, ?_, ⟨z, hz, ?_⟩, hlow⟩
  · rw [hIV]
    exact le_antisymm hph (hlow p hp (fun f hf ↦ hpT f (hmono f hf)) ⟨z, hz.trans hrest, hpz⟩)
  · rw [hIV]; exact hpT
  · exact mem_V_iff_le.mpr hpz

end Tower

/-- The stabilizer of a set of points. -/
def stab (C : Set (G ι)) : Subgroup (G ι) := MulAction.stabilizer (G ι) C

omit [Fintype ι] in
lemma mem_stab {C : Set (G ι)} {g : G ι} : g ∈ stab C ↔ g • C = C := MulAction.mem_stabilizer_iff

/-- For a closed irreducible set, `gC ⊆ C` is enough. -/
lemma mem_stab_of_subset {C : Set (G ι)} (hC : V (I C : Set (R ι)) = C) (hp : (I C).IsPrime) {g : G ι}
    (h : g • C ⊆ C) : g ∈ stab C := by
  have h1 : I C = I (g • C) := eq_of_le_of_height hp (isPrime_I_smul g hp) (I_anti h)
    (height_I_smul g C).le
  rw [mem_stab]
  refine Set.Subset.antisymm h fun c hc ↦ ?_
  rw [Set.mem_smul_set_iff_inv_smul_mem, ← hC]
  intro f hf
  -- `f(g⁻¹ c) = (tr g⁻¹ f)(c)` and `tr g⁻¹ f` vanishes on `gC`
  have h2 : tr g⁻¹ f ∈ I (g • C) := by
    rw [mem_I_smul, tr_tr, mul_inv_cancel, tr_one]
    exact hf
  rw [← h1] at h2
  have h3 := h2 c hc
  rw [ev_tr] at h3
  exact h3

omit [Fintype ι] in
/-- The ideal of a product set `Z·C` is prime, if those of `Z` and `C` are. -/
lemma isPrime_I_mul {Z C : Set (G ι)} (hZ : (I Z).IsPrime) (hC : (I C).IsPrime) : (I (Z * C)).IsPrime := by
  refine ⟨?_, fun {f h} hfh ↦ ?_⟩
  · intro htop
    obtain ⟨z, hz⟩ : Z.Nonempty := by
      by_contra hcon
      rw [Set.not_nonempty_iff_eq_empty] at hcon
      refine hZ.ne_top ((Ideal.eq_top_iff_one _).mpr ?_)
      rw [hcon, mem_I]
      simp
    obtain ⟨c, hc⟩ : C.Nonempty := by
      by_contra hcon
      rw [Set.not_nonempty_iff_eq_empty] at hcon
      refine hC.ne_top ((Ideal.eq_top_iff_one _).mpr ?_)
      rw [hcon, mem_I]
      simp
    have h1 := (Ideal.eq_top_iff_one _).mp htop (z * c) (Set.mul_mem_mul hz hc)
    rw [map_one] at h1
    exact one_ne_zero h1
  · by_contra! hcon
    obtain ⟨hf, hh⟩ := hcon
    rw [mem_I] at hf hh
    push Not at hf hh
    obtain ⟨_, ⟨z₁, hz₁, c₁, hc₁, rfl⟩, hne₁⟩ := hf
    obtain ⟨_, ⟨z₂, hz₂, c₂, hc₂, rfl⟩, hne₂⟩ := hh
    -- `f(· c₁)` and `h(· c₂)` do not vanish on `Z`, so some `z` has both nonzero
    have h1 : tr c₁ f ∉ I Z := fun hm ↦ hne₁ (by
      have := hm z₁ hz₁
      rw [ev_tr, mul_comm] at this
      exact this)
    have h2 : tr c₂ h ∉ I Z := fun hm ↦ hne₂ (by
      have := hm z₂ hz₂
      rw [ev_tr, mul_comm] at this
      exact this)
    have h3 : tr c₁ f * tr c₂ h ∉ I Z := fun hm ↦ (hZ.mem_or_mem hm).elim h1 h2
    rw [mem_I] at h3
    push Not at h3
    obtain ⟨z, hz, hzne⟩ := h3
    rw [map_mul, ev_tr, ev_tr] at hzne
    have h4 : tr z f ∉ I C := fun hm ↦ hzne (by
      have := hm c₁ hc₁
      rw [ev_tr, mul_comm] at this
      rw [this, zero_mul])
    have h5 : tr z h ∉ I C := fun hm ↦ hzne (by
      have := hm c₂ hc₂
      rw [ev_tr, mul_comm] at this
      rw [this, mul_zero])
    refine (hC.mem_or_mem (x := tr z f) (y := tr z h) ?_).elim h4 h5
    intro c hc
    rw [← map_mul, ev_tr]
    exact hfh (z * c) (Set.mul_mem_mul hz hc)

namespace Tower

variable {t : Tower ι} {r : ℕ} {C : Set (G ι)}

/-- `T_{r−1}` vanishes on `γ^x C`, `x ≤ X_{r−1}`. -/
lemma Stall.vanish_smul (h : t.Stall r C) {x : ℕ} (hx : x ≤ t.X (r - 1)) {f : R ι} (hf : f ∈ t.T (r - 1)) :
    f ∈ I (t.γ ^ x • C) := by
  have h1 := t.tr_mem (r - 1) x hx f hf
  rw [Nat.sub_add_cancel h.one_le] at h1
  exact mem_I_smul.mpr (h.vanish _ h1)

/-- **Step 2.** -/
theorem Stall.subset_of_irreducible (h : t.Stall r C) {x : ℕ} (hx : x ≤ t.X (r - 1)) {Z : Set (G ι)}
    (hZ : (I Z).IsPrime) (hZT : ∀ g ∈ Z, ∀ f ∈ t.T (r - 1), f ∈ I (g • C))
    (hmeet : ∃ s ∈ stab C, t.γ ^ x * s ∈ Z) : Z ⊆ t.γ ^ x • (stab C : Set (G ι)) := by
  obtain ⟨s, hs, hsZ⟩ := hmeet
  have hY := isPrime_I_mul hZ h.prime
  -- `γ^x C ⊆ Z C`
  have hsub : t.γ ^ x • C ⊆ Z * C := by
    have h1 : t.γ ^ x • C = (t.γ ^ x * s) • C := by rw [mul_smul, mem_stab.mp hs]
    rw [h1]
    rintro _ ⟨c, hc, rfl⟩
    exact Set.mul_mem_mul hsZ hc
  have hTY : ∀ f ∈ t.T (r - 1), f ∈ I (Z * C) := by
    rintro f hf _ ⟨g, hg, c, hc, rfl⟩
    exact hZT g hg f hf _ (Set.smul_mem_smul_set hc)
  obtain ⟨z, hz, hzC⟩ := h.point
  have hrest : t.rest (r - 1) = t.X (r - 1) + t.rest r := by
    have h1 := h.one_le
    have h2 := h.le
    have := t.rest_succ (j := r - 1) (by omega)
    rwa [Nat.sub_add_cancel h.one_le] at this
  have hheight := h.low (I (Z * C)) hY hTY ⟨x + z, by omega, I_anti (Set.singleton_subset_iff.mpr
    (hsub (by rw [pow_add]; exact Set.smul_mem_smul_set hzC)))⟩
  have hp := isPrime_I_smul (t.γ ^ x) h.prime
  have heq : I (Z * C) = I (t.γ ^ x • C) :=
    eq_of_le_of_height hY hp (I_anti hsub) (by rw [height_I_smul, h.height]; exact hheight)
  -- so `Z C ⊆ γ^x C`
  have hclosed : ∀ g ∈ Z, g • C ⊆ t.γ ^ x • C := by
    rintro g hg _ ⟨c, hc, rfl⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem, ← h.closed]
    intro f hf
    have h2 : tr (t.γ ^ x)⁻¹ f ∈ I (Z * C) := by
      rw [heq, mem_I_smul, tr_tr, mul_inv_cancel, tr_one]
      exact hf
    have h3 := h2 (g * c) (Set.mul_mem_mul hg hc)
    rw [ev_tr] at h3
    exact h3
  intro g hg
  rw [Set.mem_smul_set_iff_inv_smul_mem, SetLike.mem_coe, smul_eq_mul]
  refine mem_stab_of_subset h.closed h.prime ?_
  rw [mul_smul]
  have h1 := Set.smul_set_mono (a := (t.γ ^ x)⁻¹) (hclosed g hg)
  rwa [inv_smul_smul] at h1

/-- The stabilizer is closed. -/
theorem Stall.stab_closed (h : t.Stall r C) : V (I (stab C : Set (G ι)) : Set (R ι)) = stab C := by
  refine Set.Subset.antisymm (fun g hg ↦ ?_) (subset_V_I _)
  refine mem_stab_of_subset h.closed h.prime ?_
  rintro _ ⟨c, hc, rfl⟩
  rw [← h.closed]
  intro f hf
  have h1 : tr c f ∈ I (stab C : Set (G ι)) := by
    intro s hs
    rw [ev_tr, mul_comm]
    have h2 : s • c ∈ C := by
      have := Set.smul_mem_smul_set (a := s) hc
      rwa [mem_stab.mp hs] at this
    exact hf _ h2
  have h3 := hg _ h1
  rw [ev_tr, mul_comm] at h3
  exact h3

end Tower

end Matveev.Zero
