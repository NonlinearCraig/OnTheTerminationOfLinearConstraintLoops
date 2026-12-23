import SLC.Concise.Differences
import SLC.Branching.Rational

/-! # One short integral candidate for all phases in Proposition 68

The compressed sign pattern records zero separately. A strict inequality
costs one extra bit after each rational row has been cleared independently.
The estimate is independent of the number of rows and phases.
-/

namespace SLC.Concise.Candidate
open Branching.Short Finset Differences

variable {n b : ℕ} {I : Type} [Fintype I]

def Match {K : Type} [Zero K] [LE K] (u v : K) : Prop :=
  (0 ≤ u ↔ 0 ≤ v) ∧ (u ≤ 0 ↔ v ≤ 0)

private def face (c v : ℤ) (s : Bool) : Bool :=
  if c < v then true else if v < c then false else s

private def level (c v : ℤ) (s : Bool) : ℤ :=
  (if face c v s then c else -c) + if v = c then 0 else 1

private theorem fits (c v : ℤ) (s : Bool) :
    level c v s ≤ (if face c v s then v else -v) := by
  unfold level face
  split_ifs <;> simp_all <;> omega

private theorem reflects (c v w : ℤ)
    (h : ∀ s, level c v s ≤ (if face c v s then w else -w)) :
    Match (v-c) (w-c) := by
  have a := h true
  have z := h false
  unfold Match
  rcases lt_trichotomy c v with lt | eq | gt
  · simp [level,face,lt,ne_of_gt lt] at a
    omega
  · subst v
    simp [level,face] at a z
    omega
  · simp [level,face,gt,not_lt_of_ge gt.le,gt.ne] at z
    omega

theorem sign_box (a : I → Vec n) (c : I → ℤ) (x : Vec n)
    (ha : ∀ i j, (a i j).natAbs ≤ 2^b) (hc : ∀ i, (c i).natAbs ≤ 2^b) :
    ∃ y : Vec n, (∀ j, (y j).natAbs < 2^bits n (b+1)) ∧
      ∀ i, Match ((∑ j, a i j * x j)-c i) ((∑ j, a i j * y j)-c i) := by
  let v (i) := ∑ j, a i j * x j
  let A (k : I × Bool) : Vec n := if face (c k.1) (v k.1) k.2 then a k.1 else -a k.1
  let C (k : I × Bool) := level (c k.1) (v k.1) k.2
  have eval (k : I × Bool) (w : Vec n) : (∑ j, A k j * w j) =
      if face (c k.1) (v k.1) k.2 then (∑ j, a k.1 j * w j) else -(∑ j, a k.1 j * w j) := by
    unfold A
    split <;> simp [neg_mul]
  have ba (k : I × Bool) (j) : (A k j).natAbs ≤ 2^(b+1) := by
    have := ha k.1 j
    unfold A
    split <;> simp only [Pi.neg_apply,Int.natAbs_neg,pow_succ] <;> omega
  have bc (k : I × Bool) : (C k).natAbs ≤ 2^(b+1) := by
    have := hc k.1
    have pos : 0 < 2^b := Nat.pow_pos (by decide)
    rw [pow_succ]
    unfold C level
    split_ifs <;> omega
  obtain ⟨y,hy,small⟩ := integer A C ba bc ⟨x,by
    intro k
    rw [eval]
    exact fits _ _ _⟩
  refine ⟨y,small,fun i => reflects _ _ _ fun s => ?_⟩
  have := hy (i,s)
  rw [eval] at this
  exact this

def SmallAffine (b : ℕ) (f : Vec n → ℚ) : Prop :=
  ∃ (A : Fin n → ℚ) (c : ℚ), (∀ j, Small b (A j)) ∧ Small b c ∧
    ∀ x, f x = (∑ j, A j * (x j : ℚ)) - c

private theorem integral {f : Vec n → ℚ} (hf : SmallAffine b f) :
    ∃ (a : Vec n) (c : ℤ) (r : ℚ), 0 < r ∧
      (∀ j, (a j).natAbs ≤ 2^(b+b*(n+1))) ∧ c.natAbs ≤ 2^(b+b*(n+1)) ∧
      ∀ x, (((∑ j, a j * x j)-c : ℤ) : ℚ) = r*f x := by
  obtain ⟨A,c,h,k,e⟩ := hf
  let F (j : Option (Fin n)) := j.elim c A
  have H (j) : Small b (F j) := by
    cases j with
    | none => exact k
    | some j => exact h j
  obtain ⟨r,a,hr,bnd,v⟩ := clear_form F H
  refine ⟨fun j => a (some j),a none,r,hr,fun j => bnd (some j),bnd none,?_⟩
  intro x
  rw [e,Int.cast_sub,Int.cast_sum,mul_sub]
  simp only [Int.cast_mul,v,F,Option.elim_some,Option.elim_none,mul_assoc,← mul_sum]

def width (n b : ℕ) := bits n (b+b*(n+1)+1)

theorem common_signs (f : I → Vec n → ℚ) (hf : ∀ i, SmallAffine b (f i)) (x : Vec n) :
    ∃ y : Vec n, (∀ j, (y j).natAbs < 2^width n b) ∧ ∀ i, Match (f i x) (f i y) := by
  choose a c r pos ha hc eq using fun i => integral (hf i)
  obtain ⟨y,bnd,e⟩ := sign_box a c x ha hc
  refine ⟨y,bnd,fun i => ?_⟩
  have v := e i
  unfold Match at v ⊢
  have lo (z : Vec n) : 0 ≤ (∑ j, a i j*z j)-c i ↔ 0 ≤ f i z := by
    rw [← Int.cast_le (R := ℚ),Int.cast_zero,eq]
    constructor <;> intro h <;> nlinarith [pos i]
  have hi (z : Vec n) : (∑ j, a i j*z j)-c i ≤ 0 ↔ f i z ≤ 0 := by
    rw [← Int.cast_le (R := ℚ),Int.cast_zero,eq]
    constructor <;> intro h <;> nlinarith [pos i]
  rwa [lo,lo,hi,hi] at v

end SLC.Concise.Candidate
