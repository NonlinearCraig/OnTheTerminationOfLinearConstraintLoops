import SLC.Paper.Chain
import Mathlib.Order.WellFoundedSet

/-!
# Balancing integer edges

For a fixed finite system of integer rows there is a uniform bound on
source-coordinate differences needed to realize any average of integer
edges. Minimize the sum of the squares of all source coordinates. A
large difference allows a bounded exchange between two edges, chosen
by Dickson's lemma with conformal signs on sources and row slacks.
-/

namespace SLC.IntegerHull

open Finset

variable {n r : ℕ}

abbrev ZEdge (n : ℕ) := Vec n × Vec n

/-- A finite list of representatives dominates from below. -/
theorem finiteBasis {α β : Type} [PartialOrder β] [WellQuasiOrderedLE β]
    (s : Set α) (f : α → β) :
    ∃ (I : Type) (_ : Fintype I) (v : I → α), (∀ i, v i ∈ s) ∧
      ∀ x ∈ s, ∃ i, f (v i) ≤ f x := by
  classical
  let U := f '' s
  let T := {y | Minimal (· ∈ U) y}
  have fin : T.Finite :=
    WellQuasiOrderedLE.finite_of_isAntichain (setOf_minimal_antichain _)
  letI := fin.fintype
  have pre (y : T) : ∃ x ∈ s, f x = y.val := y.property.1
  choose v hv eq using pre
  refine ⟨T,inferInstance,v,hv,?_⟩
  intro x hx
  obtain ⟨y,le,min⟩ := (Set.isPWO_of_wellQuasiOrderedLE U).exists_le_minimal
    (Set.mem_image_of_mem f hx)
  exact ⟨⟨y,min⟩,(eq ⟨y,min⟩).le.trans le⟩

def valid (P : Rows n r) (z : ZEdge n) : Prop := P.Step z.1 z.2

private def code (a : ℤ) := (a.toNat, (-a).toNat)

private theorem conformal {a b : ℤ} (h : code a ≤ code b) :
    (0 ≤ a ∧ a ≤ b) ∨ (b ≤ a ∧ a ≤ 0) := by
  change a.toNat ≤ b.toNat ∧ (-a).toNat ≤ (-b).toNat at h
  omega

private def profile (P : Rows n r) (z : ZEdge n) :=
  ((fun j => code (z.1 j)), fun i => code (P.lhs i z))

private theorem exchanges (P : Rows n r) (j : Fin n) :
    ∃ M : ℕ, ∀ d : ZEdge n, (M:ℤ) < d.1 j →
      ∃ u : ZEdge n, profile P u ≤ profile P d ∧ 0 < u.1 j ∧ u.1 j < d.1 j := by
  obtain ⟨I,inst,v,ok,cover⟩ := finiteBasis {u : ZEdge n | 0 < u.1 j} (profile P)
  let M := ∑ i, ((v i).1 j).natAbs
  refine ⟨M,fun d hd => ?_⟩
  obtain ⟨i,hi⟩ := cover d (show 0 < d.1 j by omega)
  have small : ((v i).1 j).natAbs ≤ M := single_le_sum
    (f := fun t => ((v t).1 j).natAbs) (fun t _ => Nat.zero_le _) (mem_univ i)
  exact ⟨v i,hi,ok i,by omega⟩

private def cost (z : ZEdge n) := ∑ j, (z.1 j)^2

private theorem improve (P : Rows n r) {x y u : ZEdge n}
    (hx : valid P x) (hy : valid P y) (h : profile P u ≤ profile P (x-y))
    {j : Fin n} (left : 0 < u.1 j) (right : u.1 j < (x-y).1 j) :
    valid P (x-u) ∧ valid P (y+u) ∧ cost (x-u) + cost (y+u) < cost x + cost y := by
  have both (i : Fin r) : P.rhs i ≤ P.lhs i (x-u) ∧ P.rhs i ≤ P.lhs i (y+u) := by
    have h₁ : P.rhs i ≤ P.lhs i x := hx i
    have h₂ : P.rhs i ≤ P.lhs i y := hy i
    have conf := conformal (h.2 i)
    rw [map_sub] at conf
    rw [map_sub,map_add]
    omega
  refine ⟨fun i => (both i).1,fun i => (both i).2,?_⟩
  unfold cost
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_lt_sum
  · intro k _
    have conf := conformal (h.1 k)
    simp only [Prod.fst_sub,Prod.fst_add,Pi.sub_apply,Pi.add_apply] at conf ⊢
    have prod : 0 ≤ u.1 k * (x.1 k - y.1 k - u.1 k) := by
      rcases conf with ⟨a,b⟩ | ⟨a,b⟩
      · exact mul_nonneg a (sub_nonneg.mpr b)
      · exact mul_nonneg_of_nonpos_of_nonpos b (sub_nonpos.mpr a)
    nlinarith only [prod]
  · refine ⟨j,mem_univ _,?_⟩
    simp only [Prod.fst_sub,Prod.fst_add,Pi.sub_apply,Pi.add_apply] at right ⊢
    nlinarith only [mul_pos left (sub_pos.mpr right)]

private theorem replace {I : Type} [Fintype I] [DecidableEq I] {i l : I} (ne : i ≠ l)
    (x : I → ZEdge n) (a b : ZEdge n) {Y : Type} [AddCommGroup Y] (F : ZEdge n → Y) :
    (∑ t, F (if t = i then a else if t = l then b else x t)) =
    (∑ t, F (x t)) + (F a - F (x i)) + (F b - F (x l)) := by
  have e (t : I) : F (if t = i then a else if t = l then b else x t) =
      F (x t) + (if t = i then F a - F (x i) else 0) +
      (if t = l then F b - F (x l) else 0) := by
    by_cases h : t = i
    · subst t
      simp [ne]
    by_cases g : t = l
    · subst t
      simp [h]
    simp [h,g]
  simp only [e,sum_add_distrib,Fintype.sum_ite_eq']

/-- No dependence on the number of summands or on their average. -/
theorem balance (P : Rows n r) :
    ∃ M : Fin n → ℕ, ∀ (I : Type) [Fintype I] (z : I → ZEdge n), (∀ i, valid P (z i)) →
      ∃ x : I → ZEdge n, (∀ i, valid P (x i)) ∧ (∑ i, x i) = ∑ i, z i ∧
        ∀ i l j, (x i).1 j - (x l).1 j ≤ M j := by
  classical
  choose M exch using exchanges P
  refine ⟨M,?_⟩
  intro I inst z hz
  let S : Set (I → ZEdge n) := {x | (∀ i, valid P (x i)) ∧ (∑ i, x i) = ∑ i, z i}
  let total (x : I → ZEdge n) := ∑ i, cost (x i)
  have nonneg (x) : 0 ≤ total x :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨x,hx,minimal⟩ := Set.IsPWO.exists_minimalFor (fun x => (total x).toNat) S
    (Set.isPWO_of_wellQuasiOrderedLE _) ⟨z,hz,rfl⟩
  refine ⟨x,hx.1,hx.2,fun i l j => ?_⟩
  by_contra! large
  have ne : i ≠ l := by
    rintro rfl
    omega
  obtain ⟨u,le,pos,lt⟩ := exch j (x i - x l) large
  obtain ⟨ha,hb,strict⟩ := improve P (hx.1 i) (hx.1 l) le pos lt
  let y (t : I) := if t = i then x i-u else if t = l then x l+u else x t
  have feasible : y ∈ S := by
    constructor
    · intro t
      unfold y
      split
      · exact ha
      split
      · exact hb
      · exact hx.1 _
    · have change := replace ne x (x i-u) (x l+u) id
      simpa [y,hx.2,add_comm (x l) u,sub_eq_add_neg,add_assoc,add_left_comm,add_comm] using change
  have better : total y < total x := by
    unfold total y
    rw [replace ne]
    omega
  have better' : (total y).toNat < (total x).toNat := by
    have := nonneg y
    omega
  exact better'.not_ge (minimal feasible better'.le)

end SLC.IntegerHull
