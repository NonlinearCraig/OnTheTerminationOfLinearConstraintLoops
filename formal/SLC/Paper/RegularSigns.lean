import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Eventual signs for positive exponential polynomials (Appendix A.1 and A.4)

A finite product of operators S − r with positive r kills every sequence
considered here. At each induction step the sign of (S − r)x stabilizes,
so a positive value of x persists or a negative value persists. This
argument permits coinciding bases and exact cancellation, with no
assumption about a nonzero leading coefficient.
-/

namespace SLC.RegularSigns
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {f g : ℕ → K} {r : K}

def diff (r : K) (f : ℕ → K) (n : ℕ) := f (n+1) - r * f n

/-- A word of positive-root first differences annihilates this sequence. -/
inductive Split : (ℕ → K) → Prop where
  | zero : Split (fun _ => 0)
  | step {r : K} {f : ℕ → K} : 0 < r → Split (diff r f) → Split f

/-- Zero is a third possible eventual sign. -/
def Stable (f : ℕ → K) : Prop :=
  ∃ N, (∀ n ≥ N, 0 < f n) ∨ (∀ n ≥ N, f n = 0) ∨ (∀ n ≥ N, f n < 0)

private theorem forward {N : ℕ} (hr : 0 < r)
    (step : ∀ n ≥ N, r * f n ≤ f (n+1)) : Stable f := by
  by_cases somePos : ∃ n ≥ N, 0 < f n
  · obtain ⟨k,hk,pos⟩ := somePos
    refine ⟨k, .inl ?_⟩
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact pos
    | succ n hn ih => exact (mul_pos hr ih).trans_le (step n (hk.trans hn))
  have nn (n : ℕ) (hn : N ≤ n) : f n ≤ 0 :=
    le_of_not_gt (fun h => somePos ⟨n,hn,h⟩)
  by_cases someZero : ∃ n ≥ N, f n = 0
  · obtain ⟨k,hk,hz⟩ := someZero
    refine ⟨k, .inr (.inl ?_)⟩
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hz
    | succ n hn ih =>
      have lo := step n (hk.trans hn)
      rw [ih,mul_zero] at lo
      exact le_antisymm (nn _ (hk.trans (by omega))) lo
  exact ⟨N, .inr (.inr fun n hn =>
    lt_of_le_of_ne (nn _ hn) (fun h => someZero ⟨n,hn,h⟩))⟩

theorem Split.stable (h : Split f) : Stable f := by
  induction h with
  | zero => exact ⟨0,.inr (.inl fun _ _ => rfl)⟩
  | @step r f hr _ ih =>
    obtain ⟨N,pos|zero|neg⟩ := ih
    · exact forward (N := N) hr fun n hn => sub_nonneg.mp (pos n hn).le
    · exact forward (N := N) hr fun n hn => (sub_eq_zero.mp (zero n hn)).ge
    · have h : Stable (fun i => -f i) := by
        apply forward (N := N) hr
        intro n hn
        rw [mul_neg,neg_le_neg_iff]
        exact (sub_neg.mp (neg n hn)).le
      obtain ⟨M,p|z|q⟩ := h
      · exact ⟨M,.inr (.inr fun n hn => neg_pos.mp (p n hn))⟩
      · exact ⟨M,.inr (.inl fun n hn => neg_eq_zero.mp (z n hn))⟩
      · exact ⟨M,.inl fun n hn => neg_neg_iff_pos.mp (q n hn)⟩

namespace Split

omit [IsStrictOrderedRing K] in
theorem difference (h : Split f) (a : K) : Split (diff a f) := by
  induction h with
  | zero =>
    have z : diff a (fun _ => 0) = fun _ => 0 := by funext n; simp [diff]
    rw [z]
    exact .zero
  | @step r f hr _ ih =>
    apply step hr
    have commute : diff r (diff a f) = diff a (diff r f) := by
      funext n
      simp only [diff]
      ring
    rw [commute]
    exact ih

omit [IsStrictOrderedRing K] in
theorem add (h : Split f) (k : Split g) : Split (fun n => f n + g n) := by
  induction h generalizing g with
  | zero => simpa only [zero_add] using k
  | @step r f hr _ ih =>
    apply step hr
    have eq : diff r (fun n => f n + g n) = fun n => diff r f n + diff r g n := by
      funext n
      simp only [diff]
      ring
    rw [eq]
    exact ih (k.difference r)

omit [IsStrictOrderedRing K] in
theorem scale (h : Split f) (a : K) : Split (fun n => a * f n) := by
  induction h with
  | zero => simpa only [mul_zero] using (Split.zero (K := K))
  | @step r f hr _ ih =>
    apply step hr
    have eq : diff r (fun n => a * f n) = fun n => a * diff r f n := by
      funext n
      simp only [diff]
      ring
    rw [eq]
    exact ih

omit [IsStrictOrderedRing K] in
theorem shift (h : Split f) (t : ℕ) : Split (fun n => f (n+t)) := by
  induction h with
  | zero => exact .zero
  | @step r f hr _ ih =>
    apply step hr
    have eq : diff r (fun n => f (n+t)) = fun n => diff r f (n+t) := by
      funext n
      simp only [diff]
      rw [show n+1+t = n+t+1 by omega]
    rw [eq]
    exact ih

omit [IsStrictOrderedRing K] in
/-- Multiplication by time raises each polynomial degree by at most one. -/
theorem time (h : Split f) : Split (fun n : ℕ => (n : K) * f n) := by
  induction h with
  | zero => simpa only [mul_zero] using (Split.zero (K := K))
  | @step r f hr h ih =>
    apply step hr
    have eq : diff r (fun n : ℕ => (n : K) * f n) =
        fun n : ℕ => (n : K) * diff r f n + f (n+1) := by
      funext n
      simp only [diff,Nat.cast_add,Nat.cast_one]
      ring
    rw [eq]
    exact ih.add ((step hr h).shift 1)

omit [IsStrictOrderedRing K] in
theorem time_pow (h : Split f) (d : ℕ) : Split (fun n : ℕ => (n : K)^d * f n) := by
  induction d with
  | zero => simpa only [pow_zero,one_mul] using h
  | succ d ih => simpa only [pow_succ',mul_assoc] using ih.time

omit [IsStrictOrderedRing K] in
theorem exponential (hr : 0 < r) : Split (fun n => r^n) := by
  apply step hr
  have eq : diff r (fun n => r^n) = fun _ => 0 := by
    funext n
    simp only [diff, pow_succ', sub_self]
  rw [eq]
  exact .zero

theorem const (a : K) : Split (fun _ => a) := by
  simpa using (exponential (zero_lt_one : (0 : K) < 1)).scale a

omit [IsStrictOrderedRing K] in
theorem sum {I : Type} (s : Finset I) (u : I → ℕ → K)
    (h : ∀ i ∈ s, Split (u i)) : Split (fun n => ∑ i ∈ s, u i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Split.zero (K := K))
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

end Split

def term (ρ : K) (a : ℕ → K) (d n : ℕ) : K :=
  ρ^n * ∑ j ∈ range (d+1), a j * (n : K)^j

omit [IsStrictOrderedRing K] in
theorem term_split (hr : 0 < r) (a : ℕ → K) (d : ℕ) : Split (term r a d) := by
  have h := Split.sum (range (d+1)) (fun j n => a j * ((n : K)^j * r^n))
    fun j _ => ((Split.exponential hr).time_pow j).scale (a j)
  have e : term r a d = fun n : ℕ => ∑ j ∈ range (d+1), a j * ((n : K)^j * r^n) := by
    funext n
    rw [term, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [e]
  exact h

def series {I : Type} (s : Finset I) (ρ : I → K) (a : I → ℕ → K)
    (d : I → ℕ) (n : ℕ) : K := ∑ i ∈ s, term (ρ i) (a i) (d i) n

omit [IsStrictOrderedRing K] in
theorem series_split {I : Type} (s : Finset I) (ρ : I → K) (a : I → ℕ → K) (d : I → ℕ)
    (hr : ∀ i ∈ s, 0 < ρ i) : Split (series s ρ a d) :=
  Split.sum s (fun i => term (ρ i) (a i) (d i)) (fun i hi => term_split (hr i hi) _ _)

/-- Positive bases may repeat. Every degree, constant coefficient and
coefficient of every power can be chosen separately in the same field. -/
theorem series_stable {I : Type} (s : Finset I) (ρ : I → K) (a : I → ℕ → K) (d : I → ℕ)
    (hr : ∀ i ∈ s, 0 < ρ i) :
    Stable (fun n => ∑ i ∈ s, (ρ i)^n * ∑ j ∈ range (d i+1), a i j * (n : K)^j) :=
  (series_split s ρ a d hr).stable

end SLC.RegularSigns

