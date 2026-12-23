import SLC.Concise.LabelsSearch

/-!
# Recovering a short integral matrix from just the inequalities

Instead of computing a basis of the recession cone's span, use every
short integral direction. This permits the row-count-independent
bound of Lemma 66 to be applied separately to each matrix row.
-/

namespace SLC.Labels
open Finset IntegerHull IntegerHull.Box Branching.Short

variable {n r b : ℕ} (P : Rows n r) (M : Vec n →+ Vec n)

def rays (b : ℕ) : Finset (ZEdge n) :=
  (candidates n (rayExponent n b)).toFinset.filter fun z =>
    (∀ j, (z.1 j).natAbs ≤ 2^rayExponent n b) ∧
    (∀ j, (z.2 j).natAbs ≤ 2^rayExponent n b) ∧
    ∀ i, 0 ≤ P.lhs i z

theorem rays_iff (z : ZEdge n) : z ∈ rays P b ↔
    Bounded (2^rayExponent n b) z ∧ ∀ i, 0 ≤ P.lhs i z := by
  rw [rays,mem_filter,List.mem_toFinset]
  constructor
  · exact fun h => ⟨⟨h.2.1,h.2.2.1⟩,h.2.2.2⟩
  · rintro ⟨⟨s,t⟩,h⟩
    refine ⟨?_,s,t,h⟩
    exact List.mem_flatMap.mpr ⟨z.1,in_points (fun j => small_iff.mpr (s j)),
      List.mem_map.mpr ⟨z.2,in_points (fun j => small_iff.mpr (t j)),rfl⟩⟩

def Tested (b : ℕ) : Prop := ∀ z ∈ rays P b, z.2 = M z.1

def matrixBits (n b : ℕ) := bits n (rayExponent n b)

def validRow (b : ℕ) (i : Fin n) (a : Vec n) : Bool :=
  decide ((∀ j, (a j).natAbs ≤ 2^matrixBits n b) ∧
    ∀ z ∈ rays P b, (∑ j, z.1 j * a j) = z.2 i)

def pickRow (b : ℕ) (i : Fin n) : Vec n :=
  ((points (matrixBits n b) n).find? (validRow P b i)).getD 0

def recover (b : ℕ) : Vec n →+ Vec n where
  toFun x i := ∑ j, x j * pickRow P b i j
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [add_mul,sum_add_distrib]

theorem entry (x : Vec n) (i : Fin n) :
    M x i = ∑ j, x j * M (Rows.unitVec j) i := by
  let f := AddMonoidHom.mk' (fun u => M u i)
    (by intro u v; exact congrFun (map_add M u v) i)
  exact expansion f x

theorem recover_size (b : ℕ) : MatrixSize (recover P b) (matrixBits n b) := by
  intro i j
  have eq : recover P b (Rows.unitVec j) i = pickRow P b i j := by
    simp [recover,Rows.unitVec,ite_mul]
  rw [eq,pickRow]
  cases e : (points (matrixBits n b) n).find? (validRow P b i) with
  | none =>
    change Small _ 0
    rw [Small,abs_zero]
    positivity
  | some a =>
    have h := List.find?_some e
    rw [validRow,decide_eq_true_eq] at h
    exact small_iff.mpr (h.1 _)

theorem short_row (h : Tested P M b) (i : Fin n) :
    ∃ a ∈ points (matrixBits n b) n, validRow P b i a = true := by
  let I := (↥(rays P b)) × Bool
  let a : I → Vec n := fun k => if k.2 then k.1.val.1 else -k.1.val.1
  let c : I → ℤ := fun k => if k.2 then k.1.val.2 i else -k.1.val.2 i
  have ha (k : I) (j : Fin n) : (a k j).natAbs ≤ 2^rayExponent n b := by
    have le := ((rays_iff P _).mp k.1.property).1.1 j
    unfold a
    split <;> simpa using le
  have hc (k : I) : (c k).natAbs ≤ 2^rayExponent n b := by
    have le := ((rays_iff P _).mp k.1.property).1.2 i
    unfold c
    split <;> simpa using le
  have good (u : Vec n) : Good a c u ↔ ∀ z ∈ rays P b, (∑ j, z.1 j * u j) = z.2 i := by
    constructor
    · intro g z hz
      apply le_antisymm
      · simpa [a,c,neg_mul,sum_neg_distrib] using g (⟨z,hz⟩,false)
      · exact g (⟨z,hz⟩,true)
    · rintro g ⟨⟨z,hz⟩,t⟩
      cases t <;> simp [a,c,neg_mul,sum_neg_distrib,g _ hz]
  have ok : Good a c (fun j => M (Rows.unitVec j) i) := by
    rw [good]
    intro z hz
    rw [← entry,h z hz]
  obtain ⟨u,gu,s⟩ := integer a c ha hc ⟨_,ok⟩
  refine ⟨u,in_points (fun j => small_iff.mpr (s j).le),?_⟩
  exact decide_eq_true ⟨fun j => (s j).le,(good _).mp gu⟩

theorem recover_tested (h : Tested P M b) : Tested P (recover P b) b := by
  intro z hz
  funext i
  change z.2 i = ∑ j, z.1 j * pickRow P b i j
  unfold pickRow
  cases e : (points (matrixBits n b) n).find? (validRow P b i) with
  | none =>
    obtain ⟨u,mem,ok⟩ := short_row P M h i
    exact (List.find?_eq_none.mp e u mem ok).elim
  | some a =>
    have g := List.find?_some e
    rw [validRow,decide_eq_true_eq] at g
    exact (g.2 _ hz).symm

end SLC.Labels
