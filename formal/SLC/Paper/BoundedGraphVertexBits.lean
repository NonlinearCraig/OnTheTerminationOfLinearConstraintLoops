import SLC.Paper.BoundedGraphVertex
import SLC.Paper.BoundedGraphWidth

/-! # A common small denominator for all coordinates of a transition vertex -/

namespace SLC.BoundedGraph

open IntegerHull
variable {d r b H : ℕ} {P : Rows d r} {K : Type}
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A vertex cannot be the midpoint of two different transitions. -/
def IsVertex (P : Rows d r) (x y : Fin d → K) : Prop :=
  Isolation.FE P x y ∧ ∀ a b, Isolation.FE P (x+a) (y+b) →
    Isolation.FE P (x-a) (y-b) → a = 0 ∧ b = 0

namespace Vertex

def matrix (P : Rows d r) (i : Fin r) := Sum.elim (P.A i) (P.B i)

omit [IsStrictOrderedRing K] in
theorem sat_iff (z : Fin d ⊕ Fin d → K) :
    sat (matrix P) P.rhs z ↔ Isolation.FE P (fun i => z (.inl i)) (fun i => z (.inr i)) := by
  simp only [sat,eval,matrix,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Isolation.matrix_iff]

omit [IsStrictOrderedRing K] in
theorem of_pair {x y : Fin d → K} (h : IsVertex P x y) :
    extreme (matrix P) P.rhs (Sum.elim x y) := by
  refine ⟨(sat_iff _).mpr h.1,fun v add sub => ?_⟩
  obtain ⟨left,right⟩ := h.2 (fun i => v (.inl i)) (fun i => v (.inr i))
    ((sat_iff _).mp add) ((sat_iff _).mp sub)
  funext k
  rcases k with i|i
  · exact congrFun left i
  · exact congrFun right i

end Vertex

theorem vertex_bound (pos : 1 ≤ H) (h : Box.Height P H)
    {x y : Fin d → K} (v : IsVertex P x y) :
    ∃ q : ℕ, 0 < q ∧ q ≤ Box.bound d H ∧
      ∃ u w : Vec d, Box.Bounded (Box.bound d H) (u,w) ∧
        ∀ j, x j = (u j:K)/q ∧ y j = (w j:K)/q := by
  obtain ⟨q,hq,size,z,small,eq⟩ := Vertex.small_vertex (Vertex.matrix P) P.rhs H pos
    (by rintro i (j|j); exact (h i).2.1 j; exact (h i).2.2 j)
    (fun i => (h i).1) (Vertex.of_pair v)
  have card : 2*Fintype.card (Fin d ⊕ Fin d)+1 = 4*d+1 := by simp; omega
  rw [card] at size small
  exact ⟨q,hq,size,fun j => z (.inl j),fun j => z (.inr j),
    ⟨fun j => small (.inl j),fun j => small (.inr j)⟩,fun j => ⟨eq (.inl j),eq (.inr j)⟩⟩

/-- Applies even if the ambient polyhedron is unbounded. -/
theorem vertex_bits (h : Box.Height P (2^b))
    {x y : Fin d → K} (v : IsVertex P x y) :
    ∃ q : ℕ, 0 < q ∧ q < 2^coordinateBits d b ∧
      ∃ u w : Vec d, Box.Fits (coordinateBits d b) (u,w) ∧
        ∀ j, x j = (u j:K)/q ∧ y j = (w j:K)/q := by
  obtain ⟨q,hq,size,u,w,small,eq⟩ := vertex_bound (Nat.pow_pos (by decide)) h v
  have bits := radius_bits d b
  exact ⟨q,hq,size.trans_lt bits,u,w,
    ⟨fun j => (small.1 j).trans_lt bits,fun j => (small.2 j).trans_lt bits⟩,eq⟩

end SLC.BoundedGraph
