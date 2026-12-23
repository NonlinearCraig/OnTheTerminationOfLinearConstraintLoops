import SLC.Paper.SaturatedSparse
import Mathlib.Algebra.BigOperators.Fin

/-! # The separating vector in the support deletion algorithm of Theorem 27 -/

namespace SLC.Saturated
open Matrix Polynomial Finset
noncomputable section

variable {s n r d : ℕ} {T : Matrix (Fin s) (Fin s) ℝ} {w : Fin s → ℝ}

structure Separator (T : Matrix (Fin s) (Fin s) ℝ) (w : Fin s → ℝ) : Prop where
  nonnegative : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  annihilate : Tᵀ *ᵥ w = 0

theorem Separator.positive (z : Separator T w) : ∃ i, 0 < w i := by
  have gt : 0 < ∑ i, w i := z.total.symm ▸ one_pos
  obtain ⟨i,_,pos⟩ := (sum_pos_iff_of_nonneg (fun i _ => z.nonnegative i)).mp gt
  exact ⟨i,pos⟩

theorem Separator.zero (z : Separator T w) {v : Fin s → ℝ} (nn : ∀ i, 0 ≤ v i)
    (im : ∃ x, T *ᵥ x = v) {i : Fin s} (pos : 0 < w i) : v i = 0 := by
  have cancel : ∑ j, w j * v j = 0 := by
    obtain ⟨x,rfl⟩ := im
    change w ⬝ᵥ T *ᵥ x = 0
    rw [dotProduct_mulVec, ← mulVec_transpose, z.annihilate, zero_dotProduct]
  have le : w i * v i ≤ 0 := (single_le_sum
    (fun j _ => mul_nonneg (z.nonnegative j) (nn j)) (mem_univ i)).trans_eq cancel
  exact le_antisymm (le_of_not_gt fun h => le.not_gt (mul_pos pos h)) (nn i)

theorem separate (T : Matrix (Fin s) (Fin s) ℝ)
    (no : ¬ ∃ x, ∀ i, 1 ≤ (T *ᵥ x) i) : ∃ w, Separator T w := by
  obtain ⟨w, nn, kill, pos⟩ :=
    (SLC.Paper.farkas (fun i => Chain.row (T i)) (fun _ => 1)).mp no
  have ann : Tᵀ *ᵥ w = 0 := by
    funext j
    have eq := kill (Pi.single j 1)
    simpa [mulVec, dotProduct, Chain.row_apply, Pi.single_apply, mul_ite, mul_comm] using eq
  simp only [mul_one] at pos
  refine ⟨(∑ i, w i)⁻¹ • w, fun i => mul_nonneg (inv_pos.mpr pos).le (nn i), ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, inv_mul_cancel₀ pos.ne']
  · rw [mulVec_smul, ann, smul_zero]

variable {F : Type} [Field F] {L : Matrix (Fin n) (Fin s) F[X]}
  {D : Matrix (Fin r) (Fin s) F[X]} {g h : F[X]} {K : Matrix (Fin s) (Fin s) F[X]}
  {e : F →+* ℝ} {t : ℝ}

theorem Fiber.range (f : Fiber L r K h e t) (v : Fin s → ℝ) :
    (∃ x, K.map (eval₂RingHom e t) *ᵥ x = v) ↔
      (realQ e K h).map (evalRingHom t) *ᵥ v = 0 := by
  have eq : (realQ e K h).map (evalRingHom t) = (Q K h).map (eval₂RingHom e t) := by
    ext i j
    exact eval_map e t
  rw [eq, f.image]

theorem Fiber.interior_iff [Nonempty (Fin s)] (f : Fiber L r K h e t) :
    (∃ v ∈ feasibleSet (realQ e K h) t, ∀ i, 0 < v i) ↔
      ¬ ∃ w, Separator (K.map (eval₂RingHom e t)) w := by
  constructor
  · rintro ⟨v,mem,gt⟩ ⟨w,z⟩
    obtain ⟨i,pos⟩ := z.positive
    exact (gt i).ne' (z.zero mem.1 ((f.range _).mpr mem.2.1) pos)
  · intro no
    by_contra bad
    apply no
    apply separate
    rintro ⟨x,good⟩
    let v := K.map (eval₂RingHom e t) *ᵥ x
    have pos (i) : 0 < v i := one_pos.trans_le (good i)
    have sum := sum_pos (s := univ) (fun i _ => pos i) univ_nonempty
    have sol := (f.range v).mp ⟨x,rfl⟩
    have gt (i) : 0 < ((∑ j, v j)⁻¹ • v) i := mul_pos (inv_pos.mpr sum) (pos i)
    apply bad
    refine ⟨_, ⟨fun i => (gt i).le, ?_, ?_⟩, gt⟩
    · rw [mulVec_smul, sol, smul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, inv_mul_cancel₀ sum.ne']

theorem fails_interior [Nonempty (Fin s)] (fib : ∀ t, Fiber L r K h e t) :
    ¬ Interior (realQ e K h) ↔
      ∃ t ∈ Set.Ioo (0:ℝ) 1, ∃ w, Separator (K.map (eval₂RingHom e t)) w := by
  constructor
  · intro bad
    by_contra no
    exact bad fun t lo hi => (fib t).interior_iff.mpr fun z => no ⟨t,⟨lo,hi⟩,z⟩
  · rintro ⟨t,ht,w,z⟩ inter
    exact (fib t).interior_iff.mp (inter t ht.1 ht.2) ⟨w,z⟩

variable [LinearOrder F] [IsStrictOrderedRing F]
  {A B : Fin s → Fin n → F} {Y : Fin s → F[X]}

theorem Separator.vanish (z : Separator (K.map (eval₂RingHom e t)) w)
    (he : StrictMono e) (f : Fiber (pencil A B) r K h e t)
    (p : Acts (pencil A B) K h) (ht : t ∈ Set.Ioo 0 1)
    {i : Fin s} (pos : 0 < w i) (ker : Dual.PolyKernel A B d Y) : Y i = 0 := by
  have im := (f.range _).mpr (column_sol e ker p t)
  have eq := z.zero (column_nonneg e he ker ht) im pos
  exact Classical.byContradiction fun nz => (column_positive e he ker ht nz).ne' eq

end
end SLC.Saturated
