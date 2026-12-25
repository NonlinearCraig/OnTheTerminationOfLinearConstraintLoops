import SLC.Paper.RegularSignsMatrix

/-! # Projection to the omitted coordinates in the support induction -/

open Polynomial

namespace SLC.RegularSigns.Shift
open Finset
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

/-- Values indexed by the complementary columns. -/
abbrev Rest (P : J → Prop) := {j : J // ¬ P j}

def restrict (P : J → Prop) (x : J → Seq) (j : Rest P) := x j.val

private def fill (P : J → Prop) [DecidablePred P]
    (e : Fin (Fintype.card {j // P j}) ≃ {j // P j})
    (u : Fin (Fintype.card {j // P j}) → Seq) (v : Rest P → Seq) (j : J) : Seq :=
  if h : P j then u (e.symm ⟨j,h⟩) else v ⟨j,h⟩

private theorem family_fill (P : J → Prop) [DecidablePred P]
    (e : Fin (Fintype.card {j // P j}) ≃ {j // P j})
    {u : Fin (Fintype.card {j // P j}) → Seq} {v : Rest P → Seq} {t : Finset ℝ}
    (hu : Family t u) (hv : Family t v) : Family t (fill P e u v) := by
  obtain ⟨a,ha,rfl⟩ := hu
  obtain ⟨b,hb,rfl⟩ := hv
  refine ⟨fun s => fill P e (a s) (b s),fun s hs j => ?_,?_⟩
  · by_cases p : P j
    · simp only [fill,dif_pos p]
      exact ha s hs _
    simp only [fill,dif_neg p]
    exact hb s hs _
  funext j
  by_cases p : P j
  · simp only [fill,dif_pos p,Finset.sum_apply]
  simp only [fill,dif_neg p,Finset.sum_apply]

/-- Every solution projects. Every regular solution of the projected
equations lifts while keeping every visible coordinate and the rate set. -/
theorem eliminate_subset (T : I → J → ℝ[X]) (P : J → Prop) [DecidablePred P] :
    ∃ Q : I → Rest P → ℝ[X],
      (∀ x, Kernel T x → Kernel Q (restrict P x)) ∧
      ∀ (t : Finset ℝ) (v : Rest P → Seq), Family t v → Kernel Q v →
        ∃ y, Family t y ∧ Kernel T y ∧ restrict P y = v := by
  let e := (Fintype.equivFin {j // P j}).symm
  let A (i : I) (a : Fin (Fintype.card {j // P j})) := T i (e a).val
  let B (i : I) (b : Rest P) := T i b.val
  have divide (x : J → Seq) (i : I) :
      rows T x i = rows A (fun a => x (e a).val) i + rows B (restrict P x) i := by
    unfold rows
    rw [← Fintype.sum_subtype_add_sum_subtype P (fun j => act (T i j) (x j)),
      ← e.sum_comp (fun j => act (T i j.val) (x j.val))]
    rfl
  obtain ⟨Q,down,up⟩ := eliminate_family A B
  refine ⟨Q,fun x eq => down (fun a => x (e a).val) _ (fun i => ?_),fun t v hv eq => ?_⟩
  · rw [← divide]
    exact eq i
  obtain ⟨u,hu,solve⟩ := up t v hv eq
  have right : restrict P (fill P e u v) = v := by
    funext j
    simp only [restrict,fill,dif_neg j.property]
  have left : (fun a => fill P e u v (e a).val) = u := by
    funext a
    simp only [fill,dif_pos (e a).property,Subtype.coe_eta,e.symm_apply_apply]
  refine ⟨fill P e u v,family_fill P e hu hv,fun i => ?_,right⟩
  rw [divide,right,left]
  exact solve i

end
end SLC.RegularSigns.Shift
