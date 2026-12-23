import SLC.Paper.BoundedGraphRows
import SLC.Paper.BoundedGraphIsolation

/-!
# Finite tape acceptance as termination of a bounded deterministic loop

This is the reduction in the hardness part of Theorem 32. The machine
has a prescribed space bound. The dimensions of the output depend only
on the finite control and alphabet. The conclusion is a simulation,
not a complexity-class completeness assertion.
-/

namespace SLC.BoundedGraph.Tape

variable {Q b s d r : ℕ} (M : Machine Q b) (init : Config Q b s)
    (σ : Col Q b ≃ Fin d) (τ : Row Q b ≃ Fin r)

theorem deterministic_rows : Isolation.Deterministic (rows M init σ τ) := by
  intro x y z f g
  obtain ⟨u,v,hu,rfl,e⟩ := (integer_step M init σ τ _ _).mp f
  obtain ⟨u',v',hu',rfl,e'⟩ := (integer_step M init σ τ _ _).mp g
  have eq := point_injective σ (hu.trans hu'.symm)
  subst u'
  exact congrArg (point σ) (unique M init e e')

theorem nt_iff :
    Nontermination (rows M init σ τ).Step ↔ Nontermination (Edge M init) := by
  constructor
  · rintro ⟨_,w,_,path⟩
    choose u v hu hv good using fun t => (integer_step M init σ τ _ _).mp (path t)
    refine ⟨u 0,u,rfl,fun t => ?_⟩
    have eq := point_injective σ ((hv t).trans (hu (t+1)).symm)
    rw [← eq]
    exact good t
  · rintro ⟨_,w,_,path⟩
    exact ⟨_,fun t => point σ (w t),rfl,fun t =>
      (integer_step M init σ τ _ _).mpr ⟨_,_,rfl,rfl,path t⟩⟩

theorem bounded_top (i : Col Q b) : top s i ≤ (radius Q b s : ℤ) := by
  cases i <;> simp only [top,radius] <;> omega

theorem boxed_rows : Boxed (rows M init σ τ) (radius Q b s) := by
  have aux (x : Vec d) (h : Guard s (read σ x)) : InBox (radius Q b s) x := by
    intro j
    obtain ⟨a,b⟩ := h.1 (σ.symm j)
    simp only [read,Equiv.apply_symm_apply] at a b
    rw [abs_of_nonneg a]
    exact b.trans (bounded_top _)
  intro x y h
  obtain ⟨hx,hy,_⟩ := (rows_iff M init σ τ x y).mp h
  exact ⟨aux x hx,aux y hy⟩

variable {K : Type} [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem field_box (x y : Isolation.Point K d)
    (e : Isolation.FE (rows M init σ τ) x y) (f : Bool) (i : Col Q b) :
    0 ≤ (if f then y else x) (σ i) ∧
    (if f then y else x) (σ i) ≤ (top s i : K) := by
  have lo := e (τ (.box f false i))
  have hi := e (τ (.box f true i))
  cases f <;>
    simp [rows,form,Isolation.evaluate,AddMonoidHom.mk'_apply,slack,side,read,
      Rows.unitVec,ite_mul] at lo hi ⊢ <;> exact ⟨lo,hi⟩

/-- Boundedness is a property of the whole rational or real polyhedron,
including fractional selectors. -/
theorem bounded_rows : Isolation.Bounded K (rows M init σ τ) := by
  refine ⟨radius Q b s,Nat.cast_nonneg _,?_⟩
  intro x y h j
  obtain ⟨hx,lx⟩ := field_box M init σ τ x y h false (σ.symm j)
  obtain ⟨hy,ly⟩ := field_box M init σ τ x y h true (σ.symm j)
  simp only [Bool.false_eq_true,if_false,if_true,Equiv.apply_symm_apply] at hx lx hy ly
  have le : (top s (σ.symm j) : K) ≤ (radius Q b s : K) := by
    exact_mod_cast (bounded_top (s := s) (σ.symm j))
  rw [abs_of_nonneg hx,abs_of_nonneg hy]
  exact ⟨lx.trans le,ly.trans le⟩

/-- The boolean threshold k=S of Corollary 49 on the very same rows. -/
theorem rejection_iff :
    ¬ Reset.Accepts (Next M) (End M) init ↔
    test (rows M init σ τ) (radius Q b s) (S d (radius Q b s)) = true := by
  rw [test_iff (boxed_rows M init σ τ),
    ← (corollary49 (boxed_rows M init σ τ)).2.2.2.2.1,nt_iff,(simulation M init).1]

/-- Theorem 32's reduction, with a fixed number of variables and
inequalities for the given machine and an arbitrary input tape. -/
theorem hardness32 :
    ∃ P : Rows (Fintype.card (Col Q b)) (Fintype.card (Row Q b)),
      Isolation.Bounded ℚ P ∧ Isolation.Bounded ℝ P ∧
      Isolation.Deterministic P ∧ Boxed P (radius Q b s) ∧
      (Reset.Accepts (Next M) (End M) init ↔ Nontermination P.Step) ∧
      (¬ Reset.Accepts (Next M) (End M) init ↔ FiniteTime P.Step) ∧
      (¬ Reset.Accepts (Next M) (End M) init ↔
        test P (radius Q b s) (S (Fintype.card (Col Q b)) (radius Q b s)) = true) := by
  let cols := Fintype.equivFin (Col Q b)
  let ix := Fintype.equivFin (Row Q b)
  have box := boxed_rows M init cols ix
  have eq := (simulation M init).1.trans (nt_iff M init cols ix).symm
  exact ⟨rows M init cols ix,bounded_rows _ _ _ _,bounded_rows _ _ _ _,
    deterministic_rows _ _ _ _,box,eq,(not_congr eq).trans (terminates_iff box),
    rejection_iff M init cols ix⟩

end SLC.BoundedGraph.Tape
