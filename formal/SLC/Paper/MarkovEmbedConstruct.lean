import SLC.Paper.MarkovEmbedList

/-!
# Executable compilation to a Markov instance

The numbering uses mixed-radix arithmetic and concatenation at disjoint sums.
All matrix entries and pair indices can be computed directly from the inputs.
-/

namespace SLC.MarkovEmbed

open Matrix Reachable Markov

/-- The order n and the number m of tested pairs are part of the type. -/
structure Instance (n m : ℕ) where
  P : Matrix (Fin n) (Fin n) ℚ
  p : Fin n → ℚ
  a : Fin m → Fin n
  c : Fin m → Fin n

def Instance.valid {n m : ℕ} (L : Instance n m) : Prop := Valid L.P L.p L.a L.c
def Instance.hit {n m : ℕ} (L : Instance n m) (N : ℕ) : Prop := Hit L.P L.p L.a L.c N

section General

variable {I : Type} [Fintype I] {m : ℕ} [Nonempty (Appended I m)]
  (e : (Appended I m ⊕ Appended I m) ≃ Fin (dim (Appended I m)))
  (S : Matrix I I ℚ) (O : Matrix (Fin m) I ℚ) (u : I → ℚ)

def compileOrbit : Instance (dim (Appended I m)) m where
  P := number e (augment S O)
  p := initial e (attach O u)
  a := first e (observed I m)
  c := second e (observed I m)

theorem compileOrbit_valid : (compileOrbit e S O u).valid :=
  valid _ _ _ _ (fun _ _ h => Sum.inr.inj h)

theorem compileOrbit_iff [DecidableEq I] (N : ℕ) :
    InHull (fun j : Fin (N+1) => O *ᵥ (S ^ j.val) *ᵥ u) 0 ↔
      (compileOrbit e S O u).hit N :=
  (observed_hit S O u e N).symm

end General

/-- The state after the observation coordinates have been appended. -/
abbrev Extended (m r : ℕ) := Appended (States m r) (r+1)

def indexData (m r : ℕ) : DataIndex m r ≃ Fin (m*r+2) :=
  (Equiv.sumCongr finProdFinEquiv finTwoEquiv.symm).trans finSumFinEquiv

def indexStates (m r : ℕ) : States m r ≃ Fin ((m+2)*(m*r+2)) :=
  (Equiv.prodCongr (Equiv.refl _) (indexData m r)).trans finProdFinEquiv

def indexExtended (m r : ℕ) : Extended m r ≃ Fin ((m+2)*(m*r+2)+(r+1)) :=
  (Equiv.sumCongr (indexStates m r) (Equiv.refl _)).trans finSumFinEquiv

/-- The two halves occupy consecutive intervals of equal length. -/
def indexList (m r : ℕ) : (Extended m r ⊕ Extended m r) ≃ Fin (order m r) :=
  ((Equiv.sumCongr (indexExtended m r) (indexExtended m r)).trans finSumFinEquiv).trans
    (finCongr (by rw [order_eq,two_mul]))

variable {m r : ℕ}
  (M : Matrix (Fin r) (Fin r) ℚ) (W : Fin m → Fin r → ℚ) (b : Fin r → ℚ) (J : ℚ)

/-- Only the initial vectors W enter this function. Neither the number of
rounds nor any matrix power depending on it occurs in the construction. -/
def compileList : Instance (order m r) (r+1) :=
  compileOrbit (indexList m r) (transition m M J) (observation m b) (init W)

theorem compileList_valid : (compileList M W b J).valid :=
  compileOrbit_valid _ _ _ _

theorem compileList_diff (v : ℕ → Fin m → Fin r → ℚ)
    (recurrence : ∀ j i, v (j+1) i = M *ᵥ v j i) (k : ℕ) (t : ListIndex k m) (i : Fin (r+1)) :
    let L := compileList M (v 0) b J
    let j := (times (slot m) k t).val
    ((L.P ^ j) *ᵥ L.p) (L.a i) - ((L.P ^ j) *ᵥ L.p) (L.c i) =
      2 * beta (attach (observation m b) (init (v 0))) *
      (2 * alpha (augment (transition m M J) (observation m b))) ^ j *
      orbitList v b J k t i := by
  dsimp only [compileList,compileOrbit]
  rw [observed_diff,list_realized M v recurrence]

theorem compileList_iff (v : ℕ → Fin m → Fin r → ℚ)
    (recurrence : ∀ j i, v (j+1) i = M *ᵥ v j i) (hJ : 1 ≤ J) (k : ℕ) :
    BoundedWeights v b J k ↔ (compileList M (v 0) b J).hit (horizon m k) :=
  (orbitList_iff v b J hJ).symm.trans ((list_hull M v recurrence b J k).trans
    (compileOrbit_iff _ _ _ _ _))

end SLC.MarkovEmbed
