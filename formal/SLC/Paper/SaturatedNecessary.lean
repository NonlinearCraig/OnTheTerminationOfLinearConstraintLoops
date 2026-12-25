import SLC.Paper.SaturatedTransform
import SLC.Paper.SaturatedOptimum

/-!
# Theorem 24, necessity for a fixed nonempty support

The coefficient field embeds in the reals. The real parameter ranges
over the whole open interval, including irrational points when the
input is rational. The right limit is proved to exist and be positive.
-/

namespace SLC.Saturated
open Matrix Polynomial Finset Filter Topology
noncomputable section

variable {s n d : ℕ} {R : Matrix (Fin s) (Fin s) ℝ[X]}

/-- Normalize a positive solution by its sum. -/
private theorem normalize {v : Fin s → ℝ} [Nonempty (Fin s)] {t : ℝ}
    (pos : ∀ i, 0 < v i) (sol : R.map (evalRingHom t) *ᵥ v = 0) :
    let a := (∑ i, v i)⁻¹
    0 < a ∧ a • v ∈ feasibleSet R t ∧ ∀ i, 0 < (a • v) i := by
  have total := Finset.sum_pos (s := univ) (fun i _ => pos i) univ_nonempty
  have hp (i) : 0 < ((∑ i, v i)⁻¹ • v) i := mul_pos (inv_pos.mpr total) (pos i)
  refine ⟨inv_pos.mpr total, ⟨fun i => (hp i).le, ?_, ?_⟩, hp⟩
  · rw [mulVec_smul, sol, smul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ total.ne']

private theorem right_positive [Nonempty (Fin s)] {w : ℝ → Fin s → ℝ} (c : Fin s → ℝ)
    (sol : ∀ t, R.map (evalRingHom t) *ᵥ w t = 0)
    (cont : ∀ i, Continuous (fun t => w t i))
    (pos : ∀ t, 0 < t → t < 1 → ∀ i, 0 < w t i)
    (nn : ∀ i, 0 ≤ w 0 i) (obj : 0 < c ⬝ᵥ w 0) :
    ∃ y : ℝ, 0 < y ∧ Tendsto (phi R c) (𝓝[>] 0) (𝓝 y) := by
  let D (t : ℝ) := ∑ i, w t i
  let b := (c ⬝ᵥ w 0) / (D 0 + 1)
  have dpos : 0 < D 0 + 1 := add_pos_of_nonneg_of_pos (sum_nonneg fun i _ => nn i) one_pos
  have bp : 0 < b := div_pos obj dpos
  have strict : b * D 0 < c ⬝ᵥ w 0 := by
    have e : b * (D 0 + 1) = c ⬝ᵥ w 0 := div_mul_cancel₀ _ dpos.ne'
    linarith only [e, bp]
  have hD : Continuous D := continuous_finsetSum Finset.univ fun i _ => cont i
  have lhs : Continuous fun t => b * D t :=
    continuous_const.mul hD
  have rhs : Continuous fun t => c ⬝ᵥ w t := by
    simpa only [dotProduct, Pi.mul_apply] using
      (continuous_finsetSum Finset.univ fun i _ => continuous_const.mul (cont i))
  have near : ∀ᶠ t in 𝓝[>] (0 : ℝ), b * D t < c ⬝ᵥ w t :=
    (lhs.continuousAt.eventually_lt rhs.continuousAt strict).filter_mono nhdsWithin_le_nhds
  have interior : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 1 := Ioo_mem_nhdsGT zero_lt_one
  refine phi_limit R c ?_ bp ?_
  · filter_upwards [interior] with t ht
    exact ⟨_, (normalize (pos t ht.1 ht.2) (sol t)).2.1⟩
  · filter_upwards [interior, near] with t ht h
    have total : 0 < D t := Finset.sum_pos (fun i _ => pos t ht.1 ht.2 i) univ_nonempty
    refine le_trans ?_ (le_phi R c (normalize (pos t ht.1 ht.2) (sol t)).2.1)
    rw [dotProduct_smul, smul_eq_mul, le_inv_mul_iff₀ total, mul_comm]
    exact h.le

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  {A B : Fin s → Fin n → F} {Y : Fin s → F[X]} {K : Matrix (Fin s) (Fin s) F[X]}
  {h : F[X]} (e : F →+* ℝ)

def realQ (K : Matrix (Fin s) (Fin s) F[X]) (h : F[X]) :=
  (Q K h).map (mapRingHom e)

/-- Conditions (I) and (II), with separate objectives for the two tests. -/
structure Necessary (R : Matrix (Fin s) (Fin s) ℝ[X]) (Y : Fin s → F[X]) (c : Fin s → F) :
    Prop where
  interior : ∀ t : ℝ, 0 < t → t < 1 → ∃ v ∈ feasibleSet R t, ∀ i, 0 < v i
  ranking : (0 < ∑ i, (Y i).coeff 0 * c i) →
    ∃ y : ℝ, 0 < y ∧ Tendsto (phi R (e ∘ c)) (𝓝[>] 0) (𝓝 y)
  runtime : (0 < ∑ i, Dual.atOne (Y i) * c i) → 0 < phi R (e ∘ c) (1/2)

theorem necessary_of_acts (he : StrictMono e) (hs : 0 < s)
    (cert : Dual.PolyKernel A B d Y) (supp : ∀ i, Y i ≠ 0)
    (p : Acts (pencil A B) K h) (c : Fin s → F) :
    Necessary e (realQ e K h) Y c := by
  letI : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  let w (t : ℝ) (i : Fin s) := eval₂RingHom e t (bern d (Y i))
  have sol (t) : (realQ e K h).map (evalRingHom t) *ᵥ w t = 0 := by
    have eq : (realQ e K h).map (evalRingHom t) = (Q K h).map (eval₂RingHom e t) := by
      ext i j
      exact eval_map e t
    rw [eq]
    exact p.kernel_of_solution _ _ (bern_kernel cert)
  have pos (t : ℝ) (lo : 0 < t) (hi : t < 1) (i) : 0 < w t i := by
    unfold w bern
    rw [map_sum]
    apply Finset.sum_pos _ (Polynomial.support_nonempty.mpr (supp i))
    intro j hj
    have coef := he (lt_of_le_of_ne (cert.2.1 i j) (Polynomial.mem_support_iff.mp hj).symm)
    rw [map_zero] at coef
    simp only [map_mul, map_pow, map_sub, map_one, coe_eval₂RingHom, eval₂_C, eval₂_X]
    exact mul_pos (mul_pos coef (pow_pos lo _)) (pow_pos (sub_pos.mpr hi) _)
  have atZero (i) : w 0 i = e ((Y i).coeff 0) := by
    rw [← bern_initial (cert.1 i)]
    change eval₂ e 0 _ = _
    simpa using (eval₂_at_apply (p := bern d (Y i)) e 0)
  have atMid (i) : w (1/2) i = (1/2)^d * e (Dual.atOne (Y i)) := by
    have eq := eval₂_at_apply (p := bern d (Y i)) e (1/2)
    rw [bern_mid (cert.1 i), map_mul, map_pow, map_div₀, map_one, map_ofNat] at eq
    exact eq
  constructor
  · intro t lo hi
    obtain ⟨_, mem, pv⟩ := normalize (pos t lo hi) (sol t)
    exact ⟨_, mem, pv⟩
  · intro obj
    refine right_positive (w := w) (e ∘ c) sol
      (fun i => (bern d (Y i)).continuous_eval₂ e) pos ?_ ?_
    · intro i
      rw [atZero, ← map_zero e]
      exact he.monotone (cert.2.1 i 0)
    · have strict := he obj
      simpa [dotProduct, atZero, mul_comm] using strict
  · intro obj
    obtain ⟨a, mem, _⟩ := normalize (pos (1/2) (by norm_num) (by norm_num)) (sol _)
    apply lt_of_lt_of_le _ (le_phi _ _ mem)
    rw [dotProduct_smul, smul_eq_mul]
    apply mul_pos a
    have eq : (e ∘ c) ⬝ᵥ w (1/2) = (1/2)^d * e (∑ i, Dual.atOne (Y i) * c i) := by
      simp only [dotProduct, Function.comp_apply, atMid, map_sum, map_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [eq]
    exact mul_pos (by positivity) (by simpa using he obj)

/-- Theorem 24, necessity, including construction of the saturated
projector. The arrays enumerate the support after zero columns are removed. -/
theorem necessary24 (he : StrictMono e) (hs : 0 < s) (cert : Dual.PolyKernel A B d Y)
    (supp : ∀ i, Y i ≠ 0) (c : Fin s → F) :
    ∃ r < s, ∃ D : Matrix (Fin r) (Fin s) F[X], ∃ g K h,
      Selected (pencil A B) D ∧ Reduction D g K h ∧
      (∀ t, Fiber (pencil A B) r K h e t) ∧ Necessary e (realQ e K h) Y c := by
  let i : Fin s := ⟨0, hs⟩
  have nz : (fun j => bern d (Y j)) ≠ 0 := by
    intro z
    have pos := bern_positive (d := d) (cert.2.1 i) (supp i)
      (t := 1/2) (by norm_num) (by norm_num)
    have eq : bern d (Y i) = 0 := congrFun z i
    rw [eq, eval_zero] at pos
    exact lt_irrefl _ pos
  obtain ⟨r, lt, D, g, K, h, sel, red, act, fiber⟩ :=
    saturate (pencil A B) e (bern_kernel cert) nz
  exact ⟨r, lt, D, g, K, h, sel, red, fiber, necessary_of_acts e he hs cert supp act c⟩

end
end SLC.Saturated
