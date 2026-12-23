import SLC.Concise.LabelsBound
import SLC.Branching.Short

/-!
# Finite computations of the tight rows and the stacked label

Use Lemma 66 on J u ≥ e_i. Positive slack for an integral recession
direction is at least one. The input to the test is the coefficient
width, not an unknown geometric separation parameter.
-/

namespace SLC.Labels
open IntegerHull.Box Branching.Short

variable {n r b m w : ℕ} (P : Rows n r) (M : Vec n →+ Vec n)

def points (w : ℕ) : (n : ℕ) → List (Vec n)
  | 0 => [0]
  | d+1 => (List.range (2*2^w+1)).flatMap fun (j : ℕ) =>
      (points w d).map (fun x => Fin.cons ((j : ℤ) - (2:ℤ)^w) x)

theorem in_points {x : Vec n} (hx : FitsVec w x) : x ∈ points w n := by
  induction n with
  | zero => exact List.mem_singleton.mpr (Subsingleton.elim _ _)
  | succ d ih =>
    have b := small_iff.mp (hx 0)
    let j := (x 0 + ((2^w : ℕ) : ℤ)).toNat
    rw [points,List.mem_flatMap]
    have le : j < 2*2^w+1 := by unfold j; omega
    refine ⟨j,List.mem_range.mpr le,List.mem_map.mpr ?_⟩
    refine ⟨fun k => x k.succ, ih (fun k => hx k.succ),?_⟩
    funext i
    cases i using Fin.cases with
    | zero =>
      change (j:ℤ) - (2:ℤ)^w = x 0
      rw [← show ((2^w : ℕ):ℤ) = (2:ℤ)^w by simp]
      unfold j
      omega
    | succ i => exact Fin.cons_succ _ _ _

theorem unit_small (j : Fin n) : FitsVec 0 (Rows.unitVec j) := by
  intro i
  simp only [Small,Rows.unitVec,pow_zero]
  split <;> simp

theorem J_size (hp : Height P (2^b)) (hm : MatrixSize M m)
    (i j) : Small (growth n b m) (J P M i (Rows.unitVec j)) := by
  rw [J_apply,Rows.lhs_eq]
  have a := sum_bound (P.A i) _ (b := b) (fun j => small_iff.mpr ((hp i).2.1 j)) (unit_small j)
  have c := sum_bound (P.B i) _ (b := b) (fun j => small_iff.mpr ((hp i).2.2 j))
    (mapped M hm (unit_small j))
  unfold growth
  exact ((a.widen (a := 0+m+n+b+n) (by omega)).add c).widen (by omega)

def tightWidth (n b m : ℕ) := bits n (growth n b m)

theorem loose_small (hp : Height P (2^b)) (hm : MatrixSize M m)
    (i : Fin r) (loose : ¬ Tight P M i) :
    ∃ x, FitsVec (tightWidth n b m) x ∧ Cone P M x ∧ J P M i x ≠ 0 := by
  let a (j : Fin r) (k : Fin n) := J P M j (Rows.unitVec k)
  let c (j : Fin r) : ℤ := if j = i then 1 else 0
  have val (x : Vec n) (j : Fin r) : (∑ k, a j k * x k) = J P M j x := by
    simpa only [a,mul_comm] using (expansion (J P M j) x).symm
  have height (j : Fin r) : (c j).natAbs ≤ 2 ^ growth n b m := by
    unfold c
    split
    · exact Nat.pow_pos (by decide)
    · exact Nat.zero_le _
  unfold Tight at loose
  push Not at loose
  obtain ⟨x,hx,ne⟩ := loose
  have sat : Good a c x := by
    intro j
    rw [val]
    unfold c
    split
    · subst j
      have := hx i
      omega
    · exact hx _
  obtain ⟨y,hy,sm⟩ := integer a c
    (fun j k => small_iff.mp (J_size P M hp hm j k)) height ⟨x,sat⟩
  have eq (j) : c j ≤ J P M j y := (hy j).trans_eq (val _ _)
  refine ⟨y,fun j => small_iff.mpr (sm j).le,fun j => ?_,?_⟩
  · exact le_trans (by unfold c; split <;> simp) (eq j)
  · have : 1 ≤ J P M i y := by simpa only [c,if_true] using eq i
    omega

def testRow (b m : ℕ) (i : Fin r) : Bool :=
  (points (tightWidth n b m) n).all fun x =>
    decide ((∀ k, 0 ≤ J P M k x) → J P M i x = 0)

theorem testRow_iff (hp : Height P (2^b)) (hm : MatrixSize M m) (i) :
    testRow P M b m i = true ↔ Tight P M i := by
  rw [testRow,List.all_eq_true]
  constructor
  · intro h
    by_contra bad
    obtain ⟨x,s,c,ne⟩ := loose_small P M hp hm i bad
    exact ne (of_decide_eq_true (h x (in_points s)) c)
  · intro q x _
    exact decide_eq_true (q x)

def compute (b m : ℕ) (x : Vec n) : Label n r :=
  fun j i => if testRow P M b m i then J P M i (power M j.val x) else 0

theorem compute_eq (hp : Height P (2^b)) (hm : MatrixSize M m) (x : Vec n) :
    compute P M b m x = label P M x := by
  funext j i
  rw [compute,label_apply,observe]
  by_cases h : Tight P M i
  · rw [if_pos ((testRow_iff P M hp hm i).mpr h),if_pos h]
  · rw [if_neg (mt (testRow_iff P M hp hm i).mp h),if_neg h]
    rfl

end SLC.Labels
