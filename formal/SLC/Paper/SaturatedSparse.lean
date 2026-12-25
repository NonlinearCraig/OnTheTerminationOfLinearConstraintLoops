import SLC.Paper.SaturatedCriterion

/-!
# Sparse polynomial certificates during support deletion

The objective test is necessary even when the current support is not
minimal and condition (I) fails. In particular, feasibility near zero
is proved directly from the padded certificate.
-/

namespace SLC.Saturated
open Matrix Polynomial Finset Filter Topology
noncomputable section

variable {s n d : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  {A B : Fin s → Fin n → F} {c : Fin s → F} {ranking : Bool}
  {K : Matrix (Fin s) (Fin s) F[X]} {h : F[X]} {Y : Fin s → F[X]}
  {R : Matrix (Fin s) (Fin s) ℝ[X]}

def Sparse (A B : Fin s → Fin n → F) (c : Fin s → F) (ranking : Bool) : Prop :=
  ∃ (d : ℕ) (Y : Fin s → F[X]), Dual.PolyKernel A B d Y ∧
    0 < ∑ i, (if ranking then (Y i).coeff 0 else Dual.atOne (Y i)) * c i

omit [IsStrictOrderedRing F] in
theorem Certificate.sparse (cert : Certificate A B c ranking) : Sparse A B c ranking := by
  obtain ⟨d,Y,ker,_,obj⟩ := cert
  exact ⟨d,Y,ker,obj⟩

def Objective (R : Matrix (Fin s) (Fin s) ℝ[X]) (c : Fin s → ℝ) (ranking : Bool) : Prop :=
  if ranking then ∃ y : ℝ, 0 < y ∧ Tendsto (phi R c) (𝓝[>] 0) (𝓝 y)
  else 0 < phi R c (1/2)

def column (e : F →+* ℝ) (d : ℕ) (Y : Fin s → F[X]) (t : ℝ) :=
  fun i => eval₂RingHom e t (bern d (Y i))

variable (e : F →+* ℝ) (he : StrictMono e)

theorem column_mid (bd : ∀ i, (Y i).support ⊆ range (d+1)) (i : Fin s) :
    column e d Y (1/2) i = (1/2)^d * e (Dual.atOne (Y i)) := by
  have eq := eval₂_at_apply (p := bern d (Y i)) e (1/2)
  rw [bern_mid (bd i), map_mul, map_pow, map_div₀, map_one, map_ofNat] at eq
  exact eq

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem column_zero (bd : ∀ i, (Y i).support ⊆ range (d+1)) (i : Fin s) :
    column e d Y 0 i = e ((Y i).coeff 0) := by
  rw [← bern_initial (bd i)]
  change eval₂ e 0 _ = _
  simpa using (eval₂_at_apply (p := bern d (Y i)) e 0)

theorem column_sol (ker : Dual.PolyKernel A B d Y) (p : Acts (pencil A B) K h) (t : ℝ) :
    (realQ e K h).map (evalRingHom t) *ᵥ column e d Y t = 0 := by
  have eq : (realQ e K h).map (evalRingHom t) = (Q K h).map (eval₂RingHom e t) := by
    ext i j
    exact eval_map e t
  rw [eq]
  exact p.kernel_of_solution _ _ (bern_kernel ker)

include he

omit [IsStrictOrderedRing F] in
theorem column_positive (ker : Dual.PolyKernel A B d Y) {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    {i : Fin s} (nz : Y i ≠ 0) : 0 < column e d Y t i := by
  unfold column bern
  rw [map_sum]
  apply Finset.sum_pos _ (Polynomial.support_nonempty.mpr nz)
  intro j hj
  have coef := he (lt_of_le_of_ne (ker.2.1 i j) (Polynomial.mem_support_iff.mp hj).symm)
  rw [map_zero] at coef
  simp only [map_mul, map_pow, map_sub, map_one, coe_eval₂RingHom, eval₂_C, eval₂_X]
  exact mul_pos (mul_pos coef (pow_pos ht.1 _)) (pow_pos (sub_pos.mpr ht.2) _)

omit [IsStrictOrderedRing F] in
theorem column_nonneg (ker : Dual.PolyKernel A B d Y) {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (i : Fin s) : 0 ≤ column e d Y t i := by
  by_cases nz : Y i = 0
  · simp [column,nz,bern]
  exact (column_positive e he ker ht nz).le

theorem Sparse.rank_lt (cert : Sparse A B c ranking) : genericRank (pencil A B) < s := by
  obtain ⟨d,Y,ker,obj⟩ := cert
  have nz : (fun i => bern d (Y i)) ≠ 0 := by
    intro eq
    have nil (i : Fin s) : Y i = 0 := by
      by_contra ne
      have pos := column_positive e he ker (t := 1/2) (by constructor <;> norm_num) ne
      have z : bern d (Y i) = 0 := congrFun eq i
      simp [column,z] at pos
    simp [nil,Dual.atOne] at obj
  obtain ⟨r,lt,D,_,_,_,sel,_⟩ := saturate _ e (bern_kernel ker) nz
  exact sel.generic_rank.trans_lt lt

omit he in
private theorem lower {w c : Fin s → ℝ} {t b : ℝ}
    (nn : ∀ i, 0 ≤ w i) (sol : R.map (evalRingHom t) *ᵥ w = 0)
    (lt : b * (∑ i, w i) < c ⬝ᵥ w) :
    (feasibleSet R t).Nonempty ∧ b ≤ phi R c t := by
  have total : 0 < ∑ i, w i := by
    by_contra! le
    have z : w = 0 := funext fun i =>
      le_antisymm ((single_le_sum (fun j _ => nn j) (mem_univ i)).trans le) (nn i)
    simp [z] at lt
  let v := (∑ i, w i)⁻¹ • w
  have hv : v ∈ feasibleSet R t := by
    refine ⟨fun i => mul_nonneg (inv_pos.mpr total).le (nn i), ?_, ?_⟩
    · unfold v
      rw [mulVec_smul, sol, smul_zero]
    · simp only [v, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ total.ne']
  refine ⟨⟨v,hv⟩, le_trans ?_ (le_phi R c hv)⟩
  unfold v
  rw [dotProduct_smul, smul_eq_mul, le_inv_mul_iff₀ total, mul_comm]
  exact lt.le

theorem Sparse.objective (cert : Sparse A B c ranking) (p : Acts (pencil A B) K h) :
    Objective (realQ e K h) (e ∘ c) ranking := by
  obtain ⟨d,Y,ker,obj⟩ := cert
  let w := column e d Y
  let D (t : ℝ) := ∑ i, w t i
  let a := point ranking
  have nn (i) : 0 ≤ w a i := by
    unfold a
    cases ranking
    · exact column_nonneg e he ker (t := 1/2) (by constructor <;> norm_num) i
    · change 0 ≤ column e d Y 0 i
      rw [column_zero e ker.1, ← map_zero e]
      exact he.monotone (ker.2.1 i 0)
  have gt : 0 < (e ∘ c) ⬝ᵥ w a := by
    cases ranking
    · have eq : (e ∘ c) ⬝ᵥ w (1/2) = (1/2)^d * e (∑ i, Dual.atOne (Y i) * c i) := by
        simp only [w, dotProduct, Function.comp_apply, column_mid e ker.1,
          map_sum, map_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      change 0 < (e ∘ c) ⬝ᵥ w (1/2)
      rw [eq]
      exact mul_pos (by positivity) (by simpa using he obj)
    · change 0 < (e ∘ c) ⬝ᵥ w 0
      simpa [w,dotProduct,column_zero e ker.1,mul_comm] using he obj
  let b := ((e ∘ c) ⬝ᵥ w a) / (D a + 1)
  have dp : 0 < D a + 1 := add_pos_of_nonneg_of_pos (sum_nonneg fun i _ => nn i) one_pos
  have bp := div_pos gt dp
  have strict : b * D a < (e ∘ c) ⬝ᵥ w a := by
    have z : b * (D a + 1) = (e ∘ c) ⬝ᵥ w a := div_mul_cancel₀ _ dp.ne'
    linarith only [z, show 0 < b from bp]
  cases ranking
  · exact bp.trans_le (lower nn (column_sol e ker p a) strict).2
  · have cont (i) : Continuous (fun t => w t i) := (bern d (Y i)).continuous_eval₂ e
    have lhs : Continuous fun t => b * D t :=
      continuous_const.mul (continuous_finsetSum Finset.univ fun i _ => cont i)
    have rhs : Continuous fun t => (e ∘ c) ⬝ᵥ w t := by
      simpa only [dotProduct, Pi.mul_apply] using
        (continuous_finsetSum Finset.univ fun i _ => continuous_const.mul (cont i))
    have near : ∀ᶠ t in 𝓝[>] (0 : ℝ), b * D t < (e ∘ c) ⬝ᵥ w t :=
      (lhs.continuousAt.eventually_lt rhs.continuousAt strict).filter_mono nhdsWithin_le_nhds
    have data : ∀ᶠ t in 𝓝[>] (0:ℝ),
        (feasibleSet (realQ e K h) t).Nonempty ∧ b ≤ phi (realQ e K h) (e ∘ c) t := by
      filter_upwards [near, Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with t lt ht
      exact lower (column_nonneg e he ker ht) (column_sol e ker p t) lt
    exact phi_limit _ _ (data.mono fun _ h => h.1) bp (data.mono fun _ h => h.2)

end
end SLC.Saturated
