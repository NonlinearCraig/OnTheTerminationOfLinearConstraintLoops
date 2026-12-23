import SLC.Paper.IntegerLiftMid

/-! Relate the polynomial reverse multiplier to the real saturated
fiber. The projected polynomial realizes each positive midpoint value,
including at an accidental rank drop of the original pencil. -/

namespace SLC.IntegerLift
open Polynomial Matrix Finset

variable {n r s q d : ℕ}
    {A B : Fin q → Fin n → ℚ} {p : Fin s → Fin q}
    {R : Matrix (Fin s) (Fin s) ℝ[X]}
    {M : Matrix (Fin s) (Fin n) ℤ[X]} {E : Matrix (Fin r) (Fin n) ℤ[X]}
    {U : Matrix (Fin r) (Fin s) ℤ[X]} {V : Matrix (Fin s) (Fin r) ℚ[X]}

private theorem projected_value (h : Projected A B p R)
    (Y : Fin s → ℚ[X]) (sol : Saturated.pencil (A ∘ p) (B ∘ p) *ᵥ Y = 0) :
    R.map (evalRingHom (1/2)) *ᵥ (embedR ∘ mid ∘ Y) = 0 := by
  obtain ⟨_,_,_,_,K,b,_,_,fiber,rfl⟩ := h
  have eq : (Saturated.realQ embedR K b).map (evalRingHom (1/2)) =
      (Saturated.Q K b).map (eval₂RingHom embedR (1/2)) := by
    ext i j : 1
    exact eval_map embedR _
  rw [eq]
  have f := fiber (1/2)
  apply (f.image _).mp
  apply (f.values _).mp
  refine ⟨mapRingHom embedR ∘ Y,?_,?_⟩
  · funext j
    rw [← RingHom.map_mulVec,sol,Pi.zero_apply,map_zero]
    rfl
  · funext i
    change ((Y i).map embedR).eval (1/2) = embedR ((Y i).eval (1/2))
    rw [eval_map,← eval₂_at_apply]
    simp

private theorem positive_reverse
    (eq : Saturated.pencil (A ∘ p) (B ∘ p) = (rational M)ᵀ)
    (fac : rational M = V * rational E)
    {I : Fin r → Fin n} (nz : (E.submatrix id I).det ≠ 0)
    {Y : Fin s → ℚ[X]} (ker : Dual.PolyKernel (A ∘ p) (B ∘ p) d Y)
    (full : ∀ i, Y i ≠ 0) :
    ∃ x : Fin s → ℚ, (∀ i, 0 < x i) ∧ ∀ j, ∑ i, x i * mid (V i j) = 0 := by
  let w := fun i => Saturated.bern d (Y i)
  have e : (w ᵥ* V) ᵥ* rational E = 0 := by
    rw [vecMul_vecMul,← fac,← mulVec_transpose,← eq]
    exact Saturated.bern_kernel ker
  have lin := PencilBasis.independent_of_minor
    (PencilBasis.mapped_minor PencilBasis.liftQ PencilBasis.liftQ_injective nz)
  have sol : w ᵥ* V = 0 := (vecMul_injective_iff.mpr lin) (e.trans (zero_vecMul _).symm)
  refine ⟨mid ∘ w,fun i => Saturated.bern_positive (ker.2.1 i) (full i)
      (by norm_num) (by norm_num),fun j => ?_⟩
  change ((mid ∘ w) ᵥ* V.map mid) j = 0
  rw [← RingHom.map_vecMul,sol,Pi.zero_apply,map_zero]

private theorem lift_mid (hE : E = U * M) (hM : rational M = V * rational E)
    (y : Fin s → ℚ) (hy : ∀ j, ∑ i, y i * mid (V i j) = 0) :
    ∃ Y : Fin s → ℚ[X], (rational M)ᵀ *ᵥ Y = 0 ∧ mid ∘ Y = y := by
  let w := C ∘ y
  refine ⟨w ᵥ* P₀ U V,?_,?_⟩
  · rw [mulVec_transpose,vecMul_vecMul,projector M E U V hE hM,vecMul_zero]
  · have mw : mid ∘ w = y := funext fun i => eval_C
    have mv : y ᵥ* V.map mid = 0 := funext hy
    have eq : mid ∘ (w ᵥ* P₀ U V) = (mid ∘ w) ᵥ* (P₀ U V).map mid :=
      funext (mid.map_vecMul _ _)
    rw [eq,mw,P₀,Matrix.map_sub mid (map_sub mid),Matrix.map_one mid (map_zero mid)
      (map_one mid),Matrix.map_mul,vecMul_sub,vecMul_one,← vecMul_vecMul,mv,zero_vecMul,sub_zero]

private theorem normalize_mid [Nonempty (Fin s)] {N T : ℕ}
    (y : Fin s → ℚ) (yl : ∀ i, 1 ≤ y i) (yu : ∀ i, y i ≤ (T : ℚ))
    (le : s*T ≤ 2^N)
    (eq : R.map (evalRingHom (1/2)) *ᵥ (embedR ∘ y) = 0) :
    ∃ v ∈ Saturated.feasibleSet R (1/2), ∀ i, (1 : ℝ) / 2^N ≤ v i := by
  let z := embedR ∘ y
  let D := ∑ i, z i
  have lo (i) : 1 ≤ z i := by
    change (1 : ℝ) ≤ (y i : ℝ)
    exact_mod_cast yl i
  have pos : 0 < D := sum_pos (fun i _ => zero_lt_one.trans_le (lo i)) univ_nonempty
  have up : D ≤ (2:ℝ)^N := by
    calc
      _ ≤ ∑ _i : Fin s, (T : ℝ) := by
        apply sum_le_sum
        intro i _
        change (y i : ℝ) ≤ (T : ℝ)
        exact_mod_cast yu i
      _ = (s : ℝ)*T := by simp
      _ ≤ _ := by exact_mod_cast le
  refine ⟨D⁻¹ • z,⟨fun i => ?_,?_,?_⟩,fun i => ?_⟩
  · exact mul_nonneg (inv_pos.mpr pos).le (zero_le_one.trans (lo i))
  · rw [mulVec_smul,show R.map (evalRingHom (1/2)) *ᵥ z = 0 from eq,smul_zero]
  · simp only [Pi.smul_apply,smul_eq_mul,← mul_sum]
    exact inv_mul_cancel₀ pos.ne'
  · rw [Pi.smul_apply,smul_eq_mul,mul_comm,← div_eq_mul_inv]
    apply (div_le_div_iff₀ (pow_pos (by norm_num) _) pos).mpr
    rw [one_mul]
    exact up.trans (le_mul_of_one_le_left (pow_pos (by norm_num : (0:ℝ)<2) _).le
      (lo i))

theorem midpoint_from_basis [Nonempty (Fin s)] {N H : ℕ} (h : Projected A B p R)
    (eq : Saturated.pencil (A ∘ p) (B ∘ p) = (rational M)ᵀ)
    (hE : E = U * M) (hM : rational M = V * rational E)
    {I : Fin r → Fin n} (nz : (E.submatrix id I).det ≠ 0)
    (hv : RowHeight V H) (dv : ∀ i j, (V i j).natDegree ≤ 1)
    (le : s * midCap s r H ≤ 2^N) (hs : Support A B p) :
    ∃ v ∈ Saturated.feasibleSet R (1/2), ∀ i, (1 : ℝ) / 2^N ≤ v i := by
  obtain ⟨d,Y,ker,full⟩ := full_support A B p hs
  obtain ⟨x,xp,hx⟩ := positive_reverse eq hM nz ker full
  obtain ⟨y,yl,yu,hy⟩ := small_mid hv dv x xp hx
  obtain ⟨Z,sol,e⟩ := lift_mid hE hM y hy
  apply normalize_mid y yl yu le
  have z := projected_value h Z (by rw [eq]; exact sol)
  rwa [e] at z

end SLC.IntegerLift
