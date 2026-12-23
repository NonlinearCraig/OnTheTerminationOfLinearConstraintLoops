import SLC.Paper.Layers
import SLC.Paper.HullInteger

/-! The integer case of Proposition 63. The initial set and the successors
of a fixed state are finite. No bound on their cardinalities is part of the
input. Membership of zero in the hull is witnessed by finitely many edges. -/

namespace SLC.Reachable
open Finset Ranking

variable {n : ℕ} (P : Vec n → Vec n → Prop) (S : Set (Vec n))

def zeroInZ (R : Vec n → Vec n → Prop) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (x y : I → Vec n),
    (∀ i, R (x i) (y i)) ∧ InHull (fun i => liftZ (y i) - liftZ (x i)) 0

theorem excludes_zero {R : Vec n → Vec n → Prop} (h : HasDepth R) : ¬ zeroInZ R := by
  rintro ⟨I,inst,x,y,r,hull⟩
  let T (p q : Vec n) := ∃ i, x i = p ∧ y i = q
  apply (integer_test x y T (fun _ _ => Iff.rfl)).1.mp _ hull
  obtain ⟨k,f,hf⟩ := h
  refine ⟨k,f,?_⟩
  rintro _ _ ⟨i,rfl,rfl⟩
  exact hf _ _ (r i)

theorem integer_bound (finite : ∀ t, (layer P S t).Finite) (h : HasDepth (edges P S)) :
    boundedTime P S := by
  classical
  obtain ⟨k,f,hf⟩ := h
  let g (i : ℕ) := if hi : i < k+1 then (f ⟨i,hi⟩).eval else fun _ => 0
  apply uniform_bound P S (d := k+1) g
  · intro j _ t
    refine ⟨∑ x ∈ (finite t).toFinset, |g j x|,fun x hx =>
      (le_abs_self _).trans (single_le_sum (fun y _ => abs_nonneg (g j y)) ?_)⟩
    exact (finite t).mem_toFinset.mpr hx
  · intro x y e
    obtain ⟨i,on,_,drop⟩ := hf x y e
    refine ⟨i.val,i.isLt,by simpa [g,i.isLt] using on,?_⟩
    intro j hj
    have jlt : j < k+1 := hj.trans_lt i.isLt
    simpa only [g,dif_pos jlt] using drop ⟨j,jlt⟩ hj

/-- Full geometric equivalence on integer states, for finite initial sets
and finitely branching transitions. This also handles the empty edge set. -/
theorem proposition63_integer (init : S.Finite) (next : ∀ x, {y | P x y}.Finite) :
    (HasDepth (edges P S) ↔ boundedTime P S ∧ ¬ zeroInZ (edges P S)) ∧
    (HasDepth (edges P S) ↔ ∃ f : Affine n, Multiphase (edges P S) (fun _ : Fin 1 => f.eval)) := by
  classical
  have finite := finite_layers P S init next
  have left (h : HasDepth (edges P S)) :=
    And.intro (integer_bound _ _ finite h) (excludes_zero h)
  have make (h : boundedTime P S ∧ ¬ zeroInZ (edges P S)) :
      ∃ f : Affine n, Multiphase (edges P S) (fun _ : Fin 1 => f.eval) := by
    let E := {z : Vec n × Vec n | edges P S z.1 z.2}
    letI : Fintype E := (finite_edges P S finite h.1).fintype
    let x (z : E) := z.val.1
    let y (z : E) := z.val.2
    have tab (p q : Vec n) : edges P S p q ↔ ∃ i, x i = p ∧ y i = q := by
      constructor
      · exact fun e => ⟨⟨(p,q),e⟩,rfl,rfl⟩
      · rintro ⟨z,rfl,rfl⟩
        exact z.property
    obtain ⟨test,collapse⟩ := integer_test x y _ tab
    exact collapse.mp (test.mpr fun hull => h.2 ⟨E,inferInstance,x,y,fun z => z.property,hull⟩)
  have one : (∃ f : Affine n, Multiphase (edges P S) (fun _ : Fin 1 => f.eval)) →
      HasDepth (edges P S) := by
    rintro ⟨f,h⟩
    exact ⟨0,fun _ => f,h⟩
  exact ⟨⟨left,one ∘ make⟩,⟨make ∘ left,one⟩⟩

end SLC.Reachable
