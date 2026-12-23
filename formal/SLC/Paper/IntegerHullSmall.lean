import SLC.Paper.IntegerHullSupport
import SLC.Paper.IntegerHullDisplacements
import SLC.Paper.IntegerHullGrid

/-!
# Lemma 30 and the finite certificate in Theorem 31

Sparsify just the first edge of a displacement obstruction. To keep
one list for all lengths at once, observe that if every candidate lost
a witness at some length then a longest such witness could be
sparsified into one of those candidates, a contradiction.
-/

namespace SLC.IntegerHull
open Finset Separations

variable {n r d : ℕ} {I : Type} [Fintype I] {P : Rows n r} {v : I → QEdge n}

theorem Obstruction.shorten {R : QEdge n → Prop} {k : ℕ}
    (h : Obstruction P R d) (le : k ≤ d) : Obstruction P R k := by
  obtain ⟨x,y,ini,later⟩ := h
  exact ⟨x,y,ini,fun j hj => later j (hj.trans_le le)⟩

omit [Fintype I] in
theorem generated_subset (S : Finset I) {z : QEdge n}
    (h : Generated P (fun i : S => v i) z) : Generated P v z := by
  obtain ⟨y,⟨J,inst,u,w,_,hw,mass,sum⟩,dir⟩ := h
  exact ⟨y,⟨J,inst,fun j => (u j).val,w,fun _ => trivial,hw,mass,sum⟩,dir⟩

theorem Obstruction.small (h : Obstruction P (Generated P v) d) :
    ∃ S : Finset I, S.card ≤ 2*n+1 ∧
      Obstruction P (Generated P (fun i : S => v i)) d := by
  obtain ⟨x,y,⟨z,comb,ray⟩,later⟩ := h
  obtain ⟨S,size,new⟩ := small_support v comb
  exact ⟨S,size,x,y,⟨z,new,ray⟩,later⟩

/-- One fixed list preserves every displacement obstruction, even if
their lengths are unbounded. -/
theorem retain (P : Rows n r) (v : I → QEdge n) :
    ∃ S : Finset I, S.card ≤ 2*n+1 ∧ ∀ d,
      Obstruction P (Generated P v) d ↔ Obstruction P (Generated P (fun i : S => v i)) d := by
  classical
  let C := {S : Finset I // S.card ≤ 2*n+1}
  let F (s : C) := Generated P (fun i : s.val => v i)
  suffices found : ∃ s : C, ∀ d, Obstruction P (Generated P v) d → Obstruction P (F s) d by
    obtain ⟨s,hs⟩ := found
    refine ⟨s.val,s.property,fun d => ⟨hs d,?_⟩⟩
    rintro ⟨x,y,ini,later⟩
    exact ⟨x,y,generated_subset _ ini,later⟩
  by_contra! bad
  choose len old lost using bad
  let empty : C := ⟨∅,by simp⟩
  obtain ⟨s,_,maximal⟩ := exists_max_image univ len ⟨empty,mem_univ _⟩
  obtain ⟨T,small,new⟩ := (old s).small
  let t : C := ⟨T,small⟩
  exact lost t (new.shorten (maximal t (mem_univ _)))

theorem small_list (P : Rows n r) (v : I → QEdge n) :
    ∃ S : Finset I, S.card ≤ 2*n+1 ∧ (Nonempty I → Nonempty S) ∧
      ∀ k : ℕ, Ranked (Generated P v) (k+1) ↔
        Ranked (Generated P (fun i : S => v i)) (k+1) := by
  classical
  obtain ⟨S,small,keep⟩ := retain P v
  refine ⟨S,small,?_,fun k => ?_⟩
  · rintro ⟨i⟩
    have test : Obstruction P (Generated P v) 0 := by
      refine ⟨(v i).1,fun _ => (v i).2 - (v i).1,
        ⟨v i,Conv.single (z := i) trivial,?_⟩,fun j hj => (Nat.not_lt_zero j hj).elim⟩
      simp [Ray]
    obtain ⟨x,y,⟨z,hz,_⟩,_⟩ := (keep 0).mp test
    by_contra none
    letI : IsEmpty S := ⟨fun j => none ⟨j⟩⟩
    obtain ⟨w,_,mass,_⟩ := (fixed_weights _ _).mp hz
    simp at mass
  · rw [Aux.ranked_iff P _ (Nat.succ_pos _),Aux.ranked_iff P _ (Nat.succ_pos _),keep]

/-- Lemma 30 on the rational polyhedron. -/
theorem rational_small (P : Rows n r) :
    ∃ (I : Type) (_ : Fintype I) (v : I → QEdge n),
      Fintype.card I ≤ 2*n+1 ∧ (∀ i, Over ℚ P (v i).1 (v i).2) ∧
      ((∃ x y, Over ℚ P x y) → Nonempty I) ∧
      ∀ k : ℕ, Depth (Over ℚ P) (k+1) ↔ Ranked (Generated P v) (k+1) := by
  obtain ⟨I,inst,v,ok,h⟩ := rational_generators P
  obtain ⟨S,small,ne,keep⟩ := small_list P v
  refine ⟨S,inferInstance,fun i => v i,by simpa using small,fun i => ok _,?_,fun k => ?_⟩
  · rintro ⟨x,y,e⟩
    obtain ⟨z,hz,_⟩ := (h (x,y)).mp e
    apply ne
    by_contra none
    letI : IsEmpty I := ⟨fun i => none ⟨i⟩⟩
    obtain ⟨w,_,mass,_⟩ := (fixed_weights _ _).mp hz
    simp at mass
  · rw [← keep]
    unfold Ranked
    have eq : Over ℚ P = fun x y => Generated P v (x,y) :=
      funext fun x => funext fun y => propext (h (x,y))
    rw [eq]

/-- Lemma 30 on the integer hull, with an index bound independent of
the number of inequalities and of the depth. -/
theorem integer_small (P : Rows n r) :
    ∃ (I : Type) (_ : Fintype I) (v : I → ZEdge n),
      Fintype.card I ≤ 2*n+1 ∧ (∀ i, valid P (v i)) ∧
      ((∃ x y, P.Step x y) → Nonempty I) ∧
      ∀ k : ℕ, IntegerRank P.Step k ↔
        Ranked (Generated P (fun i => liftPair (v i))) (k+1) := by
  obtain ⟨I,inst,v,ok,h⟩ := integer_generators P
  obtain ⟨S,small,ne,keep⟩ := small_list P (fun i => liftPair (v i))
  refine ⟨S,inferInstance,fun i => v i,by simpa using small,fun i => ok _,?_,fun k => ?_⟩
  · rintro ⟨x,y,e⟩
    obtain ⟨z,hz,_⟩ := (h (liftPair (x,y))).mp (hull_single e)
    apply ne
    by_contra none
    letI : IsEmpty I := ⟨fun i => none ⟨i⟩⟩
    obtain ⟨w,_,mass,_⟩ := (fixed_weights _ _).mp hz
    simp at mass
  · rw [rank_iff_hull,← keep]
    unfold Ranked
    have eq : hull P = fun x y => Generated P (fun i => liftPair (v i)) (x,y) :=
      funext fun x => funext fun y => propext (h (x,y))
    rw [eq]

/-- The same small list in Theorem 31 preserves all depths after adding
the frozen coefficients β, with no dependence on a target depth. -/
theorem small_augmentation (P : Rows n r) :
    ∃ (I : Type) (_ : Fintype I) (v : I → ZEdge n),
      Fintype.card I ≤ 2*n+1 ∧ (∀ i, valid P (v i)) ∧
      ∀ k : ℕ, IntegerRank P.Step k ↔
        ∃ a b, Chain.Rank (K := ℚ) (Aux.edge P (fun i => liftPair (v i)) 1) (k+1) a b := by
  obtain ⟨I,inst,v,small,ok,_,keep⟩ := integer_small P
  exact ⟨I,inst,v,small,ok,fun k => (keep k).trans (Aux.rank_iff _ _ _)⟩

/-- The certificate equivalence, without a bit bound on the guessed points. -/
theorem infinite_certificate (P : Rows n r) :
    ¬ Ranking.HasDepth P.Step ↔
      ∃ (I : Type) (_ : Fintype I) (v : I → ZEdge n),
        Fintype.card I ≤ 2*n+1 ∧ (∀ i, valid P (v i)) ∧
        ∀ k : ℕ, ¬ ∃ a b, Chain.Rank (K := ℚ)
          (Aux.edge P (fun i => liftPair (v i)) 1) (k+1) a b := by
  constructor
  · intro no
    obtain ⟨I,inst,v,small,ok,keep⟩ := small_augmentation P
    exact ⟨I,inst,v,small,ok,fun k rank => no ⟨k,(keep k).mpr rank⟩⟩
  · rintro ⟨I,inst,v,_,ok,no⟩ ⟨k,rank⟩
    apply no k
    apply (Aux.rank_iff _ _ _).mp
    have H := (rank_iff_hull P k).mp rank
    exact H.mono fun _ _ e => generated_in_hull (fun i => Conv.single (ok i)) e

end SLC.IntegerHull
