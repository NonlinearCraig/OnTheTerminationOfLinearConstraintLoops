import SLC.Paper.IntegerHullAux

/-!
# Sparsifying a rational convex combination

An elementary elimination gives a nontrivial null vector whenever
there are more active weights than scalar equations. Move the weights
along this vector until one becomes zero, keeping the barycenter and
total mass fixed. An edge has two n-dimensional coordinate blocks.
-/

namespace SLC.IntegerHull

open Finset
variable {n : ℕ} {I J : Type} [Fintype I]

/-- Eliminate one pivot column per scalar equation. -/
theorem null_vector (T : Finset J) (S : Finset I) (M : J → I → ℚ)
    (h : T.card < S.card) :
    ∃ w : I → ℚ, (∀ i ∉ S, w i = 0) ∧ (∃ i, w i ≠ 0) ∧
      ∀ j ∈ T, ∑ i, w i * M j i = 0 := by
  classical
  induction T using Finset.induction_on generalizing S M with
  | empty =>
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by simpa only [card_empty] using h)
    refine ⟨fun k => if k = i then 1 else 0,?_,⟨i,by simp⟩,by simp⟩
    intro k hk
    exact if_neg (by rintro rfl; exact hk hi)
  | @insert j T hj ih =>
    rw [card_insert_of_notMem hj] at h
    by_cases zero : ∀ i ∈ S, M j i = 0
    · obtain ⟨w,hw,nz,eq⟩ := ih S M (by omega)
      refine ⟨w,hw,nz,fun t ht => ?_⟩
      rcases mem_insert.mp ht with rfl|mem
      · apply sum_eq_zero
        intro i _
        by_cases hi : i ∈ S
        · rw [zero i hi,mul_zero]
        · rw [hw i hi,zero_mul]
      · exact eq t mem
    push Not at zero
    obtain ⟨l,hl,pivot⟩ := zero
    let N (t : J) (i : I) := M t i - M j i * (M t l / M j l)
    obtain ⟨w,hw,nz,eq⟩ := ih (S.erase l) N (by rw [card_erase_of_mem hl]; omega)
    let c := (∑ i, w i * M j i) / M j l
    let u (i : I) := w i - if i = l then c else 0
    refine ⟨u,?_,?_,?_⟩
    · intro i hi
      have ne : i ≠ l := by rintro rfl; exact hi hl
      simp [u,ne,hw i (fun e => hi (mem_of_mem_erase e))]
    · obtain ⟨i,wi⟩ := nz
      have ne : i ≠ l := by rintro rfl; exact wi (hw _ (notMem_erase _ _))
      exact ⟨i,by simpa [u,ne] using wi⟩
    · intro t ht
      have result : ∑ i, u i * M t i = (∑ i, w i * M t i) - c * M t l := by
        simp [u,sub_mul,ite_mul,sum_sub_distrib]
      rw [result]
      rcases mem_insert.mp ht with same|mem
      · subst t
        exact sub_eq_zero.mpr (div_mul_cancel₀ _ pivot).symm
      · have p := eq t mem
        simp only [N,mul_sub,← mul_assoc,sum_sub_distrib,← sum_mul] at p
        unfold c
        rw [div_mul_eq_mul_div,mul_div_assoc]
        exact p

private def coords (v : I → QEdge n) (t : Unit ⊕ Fin n ⊕ Fin n) (i : I) : ℚ :=
  Sum.elim (fun _ => 1) (Sum.elim ((v i).1) ((v i).2)) t

private theorem dependence (v : I → QEdge n) (S : Finset I) (h : 2*n+1 < S.card) :
    ∃ a : I → ℚ, (∀ i ∉ S, a i = 0) ∧ (∃ i, 0 < a i) ∧
      ∑ i, a i = 0 ∧ ∑ i, a i • v i = 0 := by
  obtain ⟨a,ha,⟨i,ne⟩,eq⟩ := null_vector univ S (coords v) (by simp; omega)
  have mass : ∑ i, a i = 0 := by simpa [coords] using eq (.inl ()) (mem_univ _)
  have dir : ∑ i, a i • v i = 0 := by
    ext j
    · simpa [coords,Prod.fst_sum,sum_apply] using eq (.inr (.inl j)) (mem_univ _)
    · simpa [coords,Prod.snd_sum,sum_apply] using eq (.inr (.inr j)) (mem_univ _)
  rcases lt_or_gt_of_ne ne with neg|pos
  · refine ⟨fun j => -a j,fun j hj => by simp [ha j hj],⟨i,neg_pos.mpr neg⟩,?_,?_⟩
    · simp [mass]
    · simp [neg_smul,dir]
  · exact ⟨a,ha,⟨i,pos⟩,mass,dir⟩

private theorem sparse_weights (v : I → QEdge n) {x : QEdge n}
    (h : Conv (fun _ => True) v x) :
    ∃ w : I → ℚ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = x ∧
      (univ.filter fun i => 0 < w i).card ≤ 2*n+1 := by
  classical
  let W : Set (I → ℚ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = x}
  let supp (w : I → ℚ) := univ.filter fun i => 0 < w i
  obtain ⟨w,hw,minimal⟩ := Set.IsPWO.exists_minimalFor (fun w => (supp w).card) W
    (Set.isPWO_of_wellQuasiOrderedLE _) ((fixed_weights v x).mp h)
  refine ⟨w,hw.1,hw.2.1,hw.2.2,?_⟩
  change (supp w).card ≤ _
  by_contra! large
  obtain ⟨a,ha,⟨i,hi⟩,mass,dir⟩ := dependence v (supp w) large
  let pos := univ.filter fun j => 0 < a j
  obtain ⟨j,hj,small⟩ := exists_min_image pos (fun j => w j / a j)
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have aj := (mem_filter.mp hj).2
  let c := w j / a j
  have hc : 0 ≤ c := div_nonneg (hw.1 _) aj.le
  let u (i : I) := w i - c * a i
  have feasible : u ∈ W := by
    refine ⟨?_,?_,?_⟩
    · intro t
      apply sub_nonneg.mpr
      rcases lt_or_ge 0 (a t) with ht|ht
      · exact (le_div_iff₀ ht).mp (small t (mem_filter.mpr ⟨mem_univ _,ht⟩))
      · exact (mul_nonpos_of_nonneg_of_nonpos hc ht).trans (hw.1 t)
    · simp only [u,sum_sub_distrib,← mul_sum,mass,mul_zero,sub_zero,hw.2.1]
    · simp only [u,sub_smul,mul_smul,sum_sub_distrib,← Finset.smul_sum,dir,smul_zero,
        sub_zero,hw.2.2]
  have fewer : supp u ⊂ supp w := by
    constructor
    · intro t ht
      by_contra no
      have lt := (mem_filter.mp ht).2
      rw [show u t = w t - c * a t from rfl,ha t no,mul_zero,sub_zero] at lt
      exact no (mem_filter.mpr ⟨mem_univ _,lt⟩)
    · intro sub
      have jw : j ∈ supp w := by_contra fun no => aj.ne' (ha j no)
      have lt := (mem_filter.mp (sub jw)).2
      exact lt.ne' (sub_eq_zero.mpr (div_mul_cancel₀ _ aj.ne').symm)
  have strict := card_lt_card fewer
  exact strict.not_ge (minimal feasible strict.le)

/-- Carathéodory's bound for rational edges. A subtype of the same
finite indexing set is used so that all candidates form a finite family. -/
theorem small_support (v : I → QEdge n) {x : QEdge n}
    (h : Conv (fun _ => True) v x) :
    ∃ S : Finset I, S.card ≤ 2*n+1 ∧ Conv (fun _ => True) (fun i : S => v i) x := by
  classical
  obtain ⟨w,hw,mass,sum,small⟩ := sparse_weights v h
  let S := univ.filter fun i => 0 < w i
  have off (i : I) (hi : i ∉ S) : w i = 0 :=
    le_antisymm (le_of_not_gt fun pos => hi (mem_filter.mpr ⟨mem_univ _,pos⟩)) (hw i)
  refine ⟨S,small,(fixed_weights _ _).mpr ⟨fun i => w i,fun i => hw _,?_,?_⟩⟩
  · rw [Finset.sum_coe_sort]
    exact (Finset.sum_subset (subset_univ S) (fun i _ => off i)).trans mass
  · rw [Finset.sum_coe_sort S (fun i => w i • v i)]
    exact (Finset.sum_subset (f := fun i => w i • v i) (subset_univ S)
      (fun i _ hi => by simp [off i hi])).trans sum

end SLC.IntegerHull
