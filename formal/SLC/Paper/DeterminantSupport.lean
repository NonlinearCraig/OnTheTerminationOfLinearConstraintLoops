import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Square certificates for conic feasibility

Minimizing the positive support gives independent columns. We allow
additional unit columns but force their coefficients to be zero. Extending
the independent family to a basis this way gives a square test without
needing bordered minors for the remaining coordinates.
-/

namespace SLC.Determinant

open Finset Module

variable {I : Type} [Fintype I] {r : ℕ}

def Allowed (p : Prop) (x : ℚ) := 0 ≤ x ∧ (¬ p → x = 0)

def Represents (v : I → Fin r → ℚ) (p : I → Prop) (b : Fin r → ℚ) : Prop :=
  ∃ w : I → ℚ, (∀ i, Allowed (p i) (w i)) ∧ ∑ i, w i • v i = b

private theorem sum_on {f : I → Fin r → ℚ} {s : Set I} [Fintype s]
    (off : ∀ i ∉ s, f i = 0) : ∑ i, f i = ∑ j : s, f j := by
  classical
  rw [sum_set_coe]
  exact (sum_subset (subset_univ _) (fun i _ hi => off i (by simpa using hi))).symm

private theorem direction {v : I → Fin r → ℚ} {s : Set I}
    (dep : ¬ LinearIndepOn ℚ v s) :
    ∃ a : I → ℚ, (∀ i ∉ s, a i = 0) ∧ (∃ i, 0 < a i) ∧ ∑ i, a i • v i = 0 := by
  classical
  unfold LinearIndepOn at dep
  rw [Fintype.linearIndependent_iff] at dep
  push Not at dep
  obtain ⟨w,hw,j,nz⟩ := dep
  let a (i : I) := if h : i ∈ s then w ⟨i,h⟩ else 0
  have off (i : I) (h : i ∉ s) : a i = 0 := dif_neg h
  have eq : ∑ i, a i • v i = 0 := by
    rw [sum_on (s := s) (fun i hi => by rw [off i hi,zero_smul])]
    simpa [a] using hw
  have ne : a j ≠ 0 := by simpa [a] using nz
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨fun i => - a i,fun i hi => by simp [off i hi],⟨j,neg_pos.mpr h⟩,
      by simp [neg_smul,eq]⟩
  · exact ⟨a,off,⟨j,h⟩,eq⟩

private theorem independent {v : I → Fin r → ℚ} {p : I → Prop} {b : Fin r → ℚ}
    (h : Represents v p b) :
    ∃ w : I → ℚ, (∀ i, Allowed (p i) (w i)) ∧ ∑ i, w i • v i = b ∧
      LinearIndepOn ℚ v {i | 0 < w i} := by
  classical
  let W : Set (I → ℚ) := {w | (∀ i, Allowed (p i) (w i)) ∧ ∑ i, w i • v i = b}
  let active (w : I → ℚ) := univ.filter fun i => 0 < w i
  obtain ⟨w,hw,minimal⟩ := Set.IsPWO.exists_minimalFor (fun w => (active w).card) W
    (Set.isPWO_of_wellQuasiOrderedLE _) h
  refine ⟨w,hw.1,hw.2,?_⟩
  by_contra dep
  obtain ⟨a,off,⟨i,hi⟩,eq⟩ := direction dep
  obtain ⟨j,hj,least⟩ := exists_min_image (active a) (fun l => w l / a l)
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have aj := (mem_filter.mp hj).2
  let c := w j / a j
  have pos : 0 ≤ c := div_nonneg (hw.1 j).1 aj.le
  let u (l : I) := w l - c*a l
  have fixed (l : I) (hz : w l = 0) : u l = 0 := by
    have hl : ¬ 0 < w l := by simp [hz]
    simp [u,hz,off l hl]
  have ok : u ∈ W := by
    refine ⟨fun l => ⟨sub_nonneg.mpr ?_,fun h => fixed l ((hw.1 l).2 h)⟩,?_⟩
    · rcases lt_or_ge 0 (a l) with hl | hl
      · exact (le_div_iff₀ hl).mp (least l (mem_filter.mpr ⟨mem_univ _,hl⟩))
      · exact (mul_nonpos_of_nonneg_of_nonpos pos hl).trans (hw.1 l).1
    · simp only [u,sub_smul,mul_smul,sum_sub_distrib,← Finset.smul_sum,eq,smul_zero,sub_zero,hw.2]
  have fewer : active u ⊂ active w := by
    constructor
    · intro l hl
      by_contra hm
      have hn : ¬ 0 < w l := fun e => hm (mem_filter.mpr ⟨mem_univ _,e⟩)
      exact (mem_filter.mp hl).2.ne' (fixed l (le_antisymm (le_of_not_gt hn) (hw.1 l).1))
    · intro sub
      have wj : 0 < w j := by_contra fun hn => aj.ne' (off j hn)
      have uj := (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ j,wj⟩))).2
      exact uj.ne' (sub_eq_zero.mpr (div_mul_cancel₀ _ aj.ne').symm)
  have strict := card_lt_card fewer
  exact strict.not_ge (minimal ok strict.le)

def square (v : I → Fin r → ℚ) (f : Fin r → I) : Matrix (Fin r) (Fin r) ℚ :=
  Matrix.of fun i j => v (f j) i

open Matrix

omit [Fintype I] in
theorem square_mul (v : I → Fin r → ℚ) (f : Fin r → I) (y : Fin r → ℚ) :
    square v f *ᵥ y = ∑ i, y i • v (f i) := by
  funext i
  simp [square,Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm]

theorem square_iff (v : I → Fin r → ℚ) (p : I → Prop) (b : Fin r → ℚ)
    (units : ∀ i : Fin r, ∃ j, v j = Pi.single i 1) :
    Represents v p b ↔ ∃ f : Fin r → I, (square v f).det ≠ 0 ∧
      ∃ y : Fin r → ℚ, (∀ i, Allowed (p (f i)) (y i)) ∧ square v f *ᵥ y = b := by
  classical
  constructor
  · intro h
    obtain ⟨w,hw,e,ind⟩ := independent h
    obtain ⟨T,_,sub,spans,hi⟩ := exists_linearIndepOn_extension ind (Set.subset_univ _)
    have top : Submodule.span ℚ (Set.range (fun i : T => v i)) = ⊤ := by
      have image : Set.range (fun i : T => v i) = v '' T := by
        ext z
        simp
      rw [image]
      apply eq_top_iff.mpr
      intro x _
      rw [pi_eq_sum_univ x]
      refine Submodule.sum_mem _ fun i _ => ?_
      obtain ⟨j,hj⟩ := units i
      have mem : Pi.single i (1 : ℚ) ∈ Submodule.span ℚ (v '' T) :=
        spans ⟨j,Set.mem_univ j,hj⟩
      apply Submodule.smul_mem
      have eq : (fun j => if i = j then (1 : ℚ) else 0) = Pi.single i 1 := by
        funext j
        simp [Pi.single_apply,eq_comm]
      rwa [eq]
    have li : LinearIndependent ℚ (fun i : T => v i) := hi
    have card : Fintype.card T = r := by
      rw [linearIndependent_iff_card_eq_finrank_span.mp li,Set.finrank,top]
      simp
    let g : Fin r ≃ T := (Fintype.equivFinOfCardEq card).symm
    let f (i : Fin r) : I := g i
    have cols : LinearIndependent ℚ (square v f).col := li.comp g g.injective
    have det := ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_cols_iff_isUnit.mp cols)).ne_zero
    refine ⟨f,det,fun i => w (f i),fun i => hw _,?_⟩
    rw [square_mul]
    refine (Equiv.sum_comp g (fun j : T => w j • v j)).trans ?_
    rw [← e]
    symm
    apply sum_on
    intro i no
    have hn : ¬ 0 < w i := fun hu => no (sub hu)
    rw [le_antisymm (le_of_not_gt hn) (hw i).1,zero_smul]
  · rintro ⟨f,_,y,hy,ey⟩
    let w (i : I) := ∑ j, if f j = i then y j else 0
    refine ⟨w,fun i => ⟨?_,?_⟩,?_⟩
    · exact sum_nonneg fun j _ => ite_nonneg (hy j).1 le_rfl
    · intro hn
      apply sum_eq_zero
      intro j _
      split
      · rename_i h
        exact (hy j).2 (h.symm ▸ hn)
      · rfl
    · rw [← ey,square_mul]
      simp only [w,Finset.sum_smul,ite_smul,zero_smul]
      rw [sum_comm]
      simp

end SLC.Determinant
