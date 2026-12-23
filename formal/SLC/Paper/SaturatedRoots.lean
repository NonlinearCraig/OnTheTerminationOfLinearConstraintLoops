import SLC.Paper.SaturatedPairs
import SLC.Paper.UniformDegree

/-!
# At most n positive roots for explicit deterministic affine updates

The same exceptional set applies to all smaller supports reached by
valid deletions. Only the right-hand side test depends on the objective.
-/

namespace SLC.Saturated
open Matrix Polynomial Finset
noncomputable section

variable {F : Type} [Field F] {n s : ℕ} {A B : Fin s → Fin n → F}
  {T : Matrix (Fin n) (Fin n) F} {e : F →+* ℝ} {t z : ℝ}

theorem block_degree (T : Matrix (Fin n) (Fin n) F) : (block T).det.natDegree ≤ n := by
  have deg : Uniform.Degrees (block T) 1 := by
    intro i j
    rw [block, Matrix.of_apply]
    apply (natDegree_add_le _ _).trans
    apply max_le
    · apply (natDegree_mul_C_le _ _).trans
      apply (natDegree_sub_le _ _).trans
      simp
    · exact (natDegree_mul_C_le _ _).trans (by simp)
  simpa using deg.det

theorem block_at_one (T : Matrix (Fin n) (Fin n) F) (e : F →+* ℝ) :
    (block T).det.eval₂ e 1 = 1 := by
  change (eval₂RingHom e 1) (block T).det = 1
  have eq : (eval₂RingHom e 1).mapMatrix (block T) = 1 := by
    apply Matrix.ext
    intro i j
    change eval₂ e 1 (block T i j) = (1 : Matrix (Fin n) (Fin n) ℝ) i j
    by_cases h : i=j <;> simp [block,Matrix.one_apply,h]
  rw [RingHom.map_det,eq,Matrix.det_one]

theorem block_at (T : Matrix (Fin n) (Fin n) F) (e : F →+* ℝ) (hi : t < 1) :
    (block T).det.eval₂ e t =
      (1-t)^n * ((t/(1-t)) • (1 : Matrix (Fin n) (Fin n) ℝ) - T.map e).det := by
  have eq : (eval₂RingHom e t).mapMatrix (block T) =
      (1-t) • ((t/(1-t)) • (1 : Matrix (Fin n) (Fin n) ℝ) - T.map e)ᵀ := by
    apply Matrix.ext
    intro i j
    change eval₂ e t (block T i j) = _
    have ne := (sub_pos.mpr hi).ne'
    by_cases h : i=j
    · subst j
      simp [block]
      field_simp
      ring
    · simp [block,h]
  change (eval₂RingHom e t) (block T).det = _
  rw [RingHom.map_det,eq,Matrix.det_smul,Fintype.card_fin,Matrix.det_transpose]

def testPoints (e : F →+* ℝ) (T : Matrix (Fin n) (Fin n) F) : Finset ℝ :=
  ((block T).det.map e).roots.toFinset.filter fun t => 0 < t ∧ t < 1

theorem testPoints_bound (e : F →+* ℝ) (T : Matrix (Fin n) (Fin n) F) :
    (testPoints e T).card ≤ n :=
  (card_filter_le _ _).trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (natDegree_map_le.trans (block_degree T))))

theorem mem_testPoints :
    t ∈ testPoints e T ↔ t ∈ Set.Ioo (0:ℝ) 1 ∧ (block T).det.eval₂ e t = 0 := by
  have ne : (block T).det.map e ≠ 0 := by
    intro h
    have one := block_at_one T e
    rw [← eval_map,h,eval_zero] at one
    exact zero_ne_one one
  rw [testPoints,mem_filter,Multiset.mem_toFinset,mem_roots ne, IsRoot, eval_map]
  exact and_comm

def positiveRoots (e : F →+* ℝ) (T : Matrix (Fin n) (Fin n) F) : Finset ℝ :=
  (testPoints e T).image fun t => t / (1-t)

theorem roots_bound (e : F →+* ℝ) (T : Matrix (Fin n) (Fin n) F) :
    (positiveRoots e T).card ≤ n := card_image_le.trans (testPoints_bound e T)

theorem mem_positiveRoots :
    z ∈ positiveRoots e T ↔ 0 < z ∧ (z • (1 : Matrix (Fin n) (Fin n) ℝ) - T.map e).det = 0 := by
  rw [positiveRoots,mem_image]
  constructor
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨⟨lo,hi⟩,det⟩ := mem_testPoints.mp ht
    rw [block_at T e hi] at det
    exact ⟨div_pos lo (sub_pos.mpr hi),
      (mul_eq_zero.mp det).resolve_left (pow_ne_zero _ (sub_pos.mpr hi).ne')⟩
  · rintro ⟨lo,det⟩
    have dp : 0 < 1+z := by linarith
    have hi : z/(1+z) < 1 := (div_lt_one dp).mpr (by linarith)
    have eq : z/(1+z)/(1-z/(1+z)) = z := by
      field_simp [show 1-z/(1+z) ≠ 0 from (sub_pos.mpr hi).ne']
      ring
    refine ⟨z/(1+z), mem_testPoints.mpr ⟨⟨div_pos lo dp,hi⟩,?_⟩,eq⟩
    rw [block_at T e hi,eq,det,mul_zero]

/-- Check interior feasibility only at roots. The endpoints never enter the set. -/
theorem Paired.interior_iff [Nonempty (Fin s)] (pairs : Paired A B T) (P : Projector e A B) :
    Interior P.R ↔ ∀ t ∈ testPoints e T, ∃ v ∈ feasibleSet P.R t, ∀ i, 0 < v i := by
  constructor
  · intro h t ht
    obtain ⟨⟨lo,hi⟩,_⟩ := mem_testPoints.mp ht
    exact h t lo hi
  · intro h t lo hi
    apply (P.fiber t).interior_iff.mpr
    rintro ⟨w,sep⟩
    have ht := mem_testPoints.mpr ⟨⟨lo,hi⟩,pairs.singular P sep⟩
    exact (P.fiber t).interior_iff.mp (h t ht) ⟨w,sep⟩

theorem Paired.positiveRoots_iff [Nonempty (Fin s)] (pairs : Paired A B T) (P : Projector e A B) :
    Interior P.R ↔ ∀ z ∈ positiveRoots e T,
      ∃ v ∈ feasibleSet P.R (z/(1+z)), ∀ i, 0 < v i := by
  constructor
  · intro h z hz
    have lo := (mem_positiveRoots.mp hz).1
    have dp : 0 < 1+z := by linarith
    exact h _ (div_pos lo dp) ((div_lt_one dp).mpr (by linarith))
  · intro h
    apply (pairs.interior_iff P).mpr
    intro t ht
    have dt := sub_pos.mpr (mem_testPoints.mp ht).1.2
    have pos := div_pos (mem_testPoints.mp ht).1.1 dt
    have eq : t/(1-t)/(1+t/(1-t)) = t := by
      field_simp [show 1+t/(1-t) ≠ 0 by positivity]
      ring
    have atRoot := h (t/(1-t)) (mem_image.mpr ⟨t,ht,rfl⟩)
    rwa [eq] at atRoot

end
end SLC.Saturated
