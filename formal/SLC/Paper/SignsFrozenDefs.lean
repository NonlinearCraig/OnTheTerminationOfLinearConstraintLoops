import SLC.Paper.SeparationChain

/-! Frozen sum of two loops. One coordinate h carries the first scale,
and the second scale is the common right-hand-side multiplier minus h. -/

namespace SLC.Separations
open Finset

def Scaled {K : Type} [CommRing K] [LinearOrder K] (P : Loop) (s : K)
    (x y : Fin P.dim → K) : Prop :=
  ∀ i, s * P.data.rhs i ≤ (∑ j, (P.data.A i j : K) * x j) + ∑ j, (P.data.B i j : K) * y j

def leftPart (P Q : Loop) {K : Type} (x : Fin (P.dim+Q.dim+1) → K) (j : Fin P.dim) :=
  x (Fin.castAdd Q.dim j).succ

def rightPart (P Q : Loop) {K : Type} (x : Fin (P.dim+Q.dim+1) → K) (j : Fin Q.dim) :=
  x (Fin.natAdd P.dim j).succ

namespace Freeze

abbrev Row (d : ℕ) := ℤ × Vec d × Vec d

def rows {d r : ℕ} (u : Fin r → Row d) : Rows d r where
  rhs i := (u i).1
  lhs i := AddMonoidHom.mk' (fun z =>
    (∑ j, (u i).2.1 j * z.1 j) + ∑ j, (u i).2.2 j * z.2 j) (by
      intro x y
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, sum_add_distrib]
      omega)

def join (P Q : Loop) (t : ℤ) (x : Vec P.dim) (y : Vec Q.dim) :
    Vec (P.dim+Q.dim+1) := Fin.cons t (Fin.append x y)

def specs (P Q : Loop) : Fin (4+(P.rows+Q.rows)) → Row (P.dim+Q.dim+1) :=
  let e := fun k => join P Q k 0 0
  Fin.append ![(0,e 1,e 0),(-1,e (-1),e 0),(0,e (-1),e 1),(0,e 1,e (-1))]
    (Fin.append
      (fun i : Fin P.rows =>
        (0,join P Q (-P.data.rhs i) (P.data.A i) 0,join P Q 0 (P.data.B i) 0))
      (fun i : Fin Q.rows =>
        (Q.data.rhs i,join P Q (Q.data.rhs i) 0 (Q.data.A i),join P Q 0 0 (Q.data.B i))))

end Freeze

/-- Lemma 40's second construction. It adds one column per endpoint and four rows. -/
def frozen (P Q : Loop) : Loop :=
  ⟨P.dim+Q.dim+1,4+(P.rows+Q.rows),Freeze.rows (Freeze.specs P Q)⟩

end SLC.Separations
