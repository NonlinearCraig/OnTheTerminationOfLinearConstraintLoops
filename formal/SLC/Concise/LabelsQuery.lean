import SLC.Concise.LabelsFinite

/-!
# Finding a representative edge of a specified label

The augmented system writes equality to the requested label by pairs
of weak inequalities. A short witness exists independently of the
magnitudes of the endpoints of the original edge.
-/

namespace SLC.Labels
open Finset IntegerHull.Box

variable {n r b m : ℕ} (P : Rows n r) (M : Vec n →+ Vec n)

def labelBits (h : Label n r) := ∑ j, ∑ i, ((h j i).natAbs.log2 + 1)

theorem labelFits (h : Label n r) : Inside (2^labelBits h) h := by
  intro j i
  have le : (h j i).natAbs.log2 + 1 ≤ labelBits h := calc
    _ ≤ ∑ k, ((h j k).natAbs.log2 + 1) :=
      single_le_sum (fun k _ => Nat.zero_le _) (mem_univ i)
    _ ≤ _ := single_le_sum (f := fun z => ∑ k, ((h z k).natAbs.log2 + 1))
      (fun k _ => Nat.zero_le _) (mem_univ j)
  by_cases z : (h j i).natAbs = 0
  · rw [z]; exact Nat.zero_le _
  exact ((Nat.log2_lt z).mp le).le

theorem bits_le {h : Label n r} {w : ℕ} (inside : Inside (2^w) h) :
    labelBits h ≤ n * (r * (w+1)) := by
  have dim : (∑ _ : Fin n, ∑ _ : Fin r, (w+1)) = n * (r * (w+1)) := by simp
  rw [← dim]
  refine sum_le_sum fun j _ => sum_le_sum fun i _ => ?_
  have lt : (h j i).natAbs < 2^(w+1) := by
    have h1 := inside j i
    have h2 : 0 < 2^w := Nat.pow_pos (by decide)
    rw [pow_succ]
    omega
  by_cases z : (h j i).natAbs = 0
  · rw [z]; simp
  exact (Nat.log2_lt z).mpr lt

abbrev Index (n r : ℕ) := Fin r ⊕ (Fin n × Fin r × Bool)

def magnitude (n b m s : ℕ) := b+s+n*(m+n)+growth n b m

def sizeBound (n r b m s : ℕ) :=
  edgeBits n (magnitude n b m s) (r+n*(r*2))

noncomputable def scalar (j : Fin n) (i : Fin r) : (Vec n × Vec n) →+ ℤ where
  toFun z := label P M z.1 j i
  map_zero' := by simp
  map_add' a z := by simp

noncomputable def req : Index n r → (Vec n × Vec n) →+ ℤ
  | .inl i => P.lhs i
  | .inr (j,i,true) => scalar P M j i
  | .inr (j,i,false) => -(scalar P M j i)

def constant (h : Label n r) : Index n r → ℤ
  | .inl i => P.rhs i
  | .inr (j,i,true) => h j i
  | .inr (j,i,false) => -(h j i)

theorem req_iff (h : Label n r) (x y : Vec n) :
    (∀ k, constant P h k ≤ req P M k (x,y)) ↔ P.Step x y ∧ label P M x = h := by
  constructor
  · intro e
    exact ⟨fun i => e (.inl i),funext fun j => funext fun i =>
      le_antisymm (neg_le_neg_iff.mp (e (.inr (j,i,false)))) (e (.inr (j,i,true)))⟩
  · rintro ⟨e,a⟩ (i|⟨j,i,t⟩)
    · exact e _
    · cases t <;> simp [constant,req,scalar,a]

private theorem coeff (hp : Height P (2^b)) (hm : MatrixSize M m)
    (h : Label n r) (j : Fin n) (i : Fin r) (k : Fin n) :
    Small (magnitude n b m (labelBits h)) (label P M (Rows.unitVec k) j i) := by
  rw [label_apply]
  apply (observed_size P M hp hm (iterated M hm (unit_small k) j.val) i).widen
  have := Nat.mul_le_mul_right (m+n) j.isLt.le
  unfold magnitude
  omega

private theorem entries (hp : Height P (2^b)) (hm : MatrixSize M m)
    (h : Label n r) (k : Index n r) :
    let u := magnitude n b m (labelBits h)
    (constant P h k).natAbs ≤ 2^u ∧
    (∀ j, (req P M k (Rows.unitVec j,0)).natAbs ≤ 2^u) ∧
    (∀ j, (req P M k (0,Rows.unitVec j)).natAbs ≤ 2^u) := by
  have lhs : 2^b ≤ (2:ℕ)^magnitude n b m (labelBits h) :=
    Nat.pow_le_pow_right (by decide) (by unfold magnitude; omega)
  rcases k with i|⟨j,i,t⟩
  · exact ⟨(hp i).1.trans lhs,fun a => ((hp i).2.1 a).trans lhs,fun a => ((hp i).2.2 a).trans lhs⟩
  · have small := (labelFits h j i).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show labelBits h ≤ magnitude n b m (labelBits h)
        by unfold magnitude; omega))
    have value (a) := small_iff.mp (coeff P M hp hm h j i a)
    cases t <;> simp [constant,req,scalar,small,value]

theorem short_query (hp : Height P (2^b)) (hm : MatrixSize M m)
    (h : Label n r) {x y : Vec n} (e : P.Step x y) (q : label P M x = h) :
    ∃ a z, P.Step a z ∧ label P M a = h ∧
      FitsVec (sizeBound n r b m (labelBits h)) a ∧
      FitsVec (sizeBound n r b m (labelBits h)) z := by
  let R := r+n*(r*2)
  let u := magnitude n b m (labelBits h)
  have size : Fintype.card (Index n r) = R := by simp [Index,R]
  let σ := (Fintype.equivFinOfCardEq size).symm
  let Q : Rows n R := ⟨fun k => req P M (σ k),fun k => constant P h (σ k)⟩
  have height : Height Q (2^u) := fun k => entries P M hp hm h (σ k)
  have edge : Q.Step x y := fun k => (req_iff P M h x y).mpr ⟨e,q⟩ (σ k)
  obtain ⟨⟨a,z⟩,hz,s,_⟩ := bounded_below Q (Nat.pow_pos (by decide)) height (x,y) edge
  have step : P.Step a z ∧ label P M a = h := by
    apply (req_iff P M h a z).mp
    intro k
    obtain ⟨j,rfl⟩ := σ.surjective k
    exact hz j
  obtain ⟨sa,sz⟩ := s.fits (show R < 2^R from Nat.lt_two_pow_self)
  exact ⟨a,z,step.1,step.2,fun j => small_iff.mpr (sa j).le,fun j => small_iff.mpr (sz j).le⟩

end SLC.Labels
