import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Proposition 68, the residual guard test

For a sequence annihilated by d+1 forward differences, the sign at
infinity is the sign of the last nonzero forward difference at zero.
Testing a shifted residue class uses exactly d+1 consecutive samples
of that subsequence. All rows and all phases have a common cutoff.
-/

namespace SLC.Concise.Differences
open Finset

abbrev Seq := ℕ → ℚ

def delta (f : Seq) : Seq := fun t => f (t+1) - f t

def Degree (d : ℕ) (f : Seq) : Prop := delta^[d+1] f = 0

/-- Ignore zero coefficients from the top of the difference table. -/
def last : ℕ → Seq → ℚ
  | 0, f => f 0
  | d+1, f => if last d (delta f) = 0 then f 0 else last d (delta f)

theorem samples (d : ℕ) (f g : Seq) (h : ∀ t ≤ d, f t = g t) : last d f = last d g := by
  induction d generalizing f g with
  | zero => exact h 0 le_rfl
  | succ d ih =>
    have e := ih (delta f) (delta g) (fun t ht => by
      simp only [delta,h t (by omega),h (t+1) (by omega)])
    rw [last,last,e,h 0 (by omega)]

def Positive (f : Seq) : Prop := ∃ ε : ℚ, 0 < ε ∧ ∃ N, ∀ t ≥ N, ε ≤ f t

private theorem grows (f : Seq) (h : Positive (delta f)) : Positive f := by
  obtain ⟨ε,pos,N,hN⟩ := h
  obtain ⟨m,hm⟩ := exists_nat_gt ((1-f N)/ε)
  have low (k : ℕ) : f N + k*ε ≤ f (N+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have step := hN (N+k) (by omega)
      unfold delta at step
      rw [Nat.cast_succ,← Nat.add_assoc]
      linarith
  refine ⟨1,one_pos,N+m,fun t ht => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ t by omega)
  have le : (m : ℚ) ≤ k := by exact_mod_cast (show m ≤ k by omega)
  linarith only [low k,(div_lt_iff₀ pos).mp hm,mul_le_mul_of_nonneg_right le pos.le]

private theorem flat {f : Seq} (h : delta f = 0) (t : ℕ) : f t = f 0 := by
  induction t with
  | zero => rfl
  | succ t ih => exact (sub_eq_zero.mp (show f (t+1)-f t = 0 from congrFun h t)).trans ih

structure Sign (a : ℚ) (f : Seq) : Prop where
  zero : a = 0 → f = 0
  pos : 0 < a → Positive f
  neg : a < 0 → Positive (-f)

private theorem flat_sign {f : Seq} (h : delta f = 0) : Sign (f 0) f := by
  refine ⟨fun z => funext fun t => (flat h t).trans z,
    fun p => ⟨f 0,p,0,fun t _ => (flat h t).ge⟩,
    fun p => ⟨-f 0,neg_pos.mpr p,0,fun t _ => ?_⟩⟩
  change -f 0 ≤ -f t
  rw [flat h t]

theorem sign {d : ℕ} {f : Seq} (h : Degree d f) : Sign (last d f) f := by
  induction d generalizing f with
  | zero => exact flat_sign (show delta f = 0 from h)
  | succ d ih =>
    have a := ih (f := delta f) (by rwa [Degree,Function.iterate_succ_apply] at h)
    rw [last]
    split
    · exact flat_sign (a.zero ‹_›)
    · refine ⟨fun e => (‹last d (delta f) ≠ 0› e).elim,fun p => grows f (a.pos p),?_⟩
      intro p
      apply grows
      have e : delta (-f) = -(delta f) := by
        funext t
        simp only [delta,Pi.neg_apply,neg_sub_neg,neg_sub]
      rw [e]
      exact a.neg p

theorem eventual_iff {d : ℕ} {f : Seq} (h : Degree d f) :
    (∃ N, ∀ t ≥ N, 0 ≤ f t) ↔ 0 ≤ last d f := by
  constructor
  · rintro ⟨N,hN⟩
    by_contra! neg
    obtain ⟨ε,p,m,hm⟩ := (sign h).neg neg
    have b := hm (max N m) (le_max_right _ _)
    rw [Pi.neg_apply] at b
    linarith only [b,hN _ (le_max_left N m),p]
  · intro le
    rcases le.eq_or_lt with e|p
    · have z := (sign h).zero e.symm
      exact ⟨0,fun t _ => (congrFun z t).ge⟩
    · obtain ⟨ε,pos,N,hN⟩ := (sign h).pos p
      exact ⟨N,fun t ht => pos.le.trans (hN t ht)⟩

def phase {s : ℕ} (d : ℕ) (a : Fin s) (f : Seq) : Seq :=
  fun k => f (a.val + s*(d+1+k))

/-- Look only at indices d+1 through 2d+1 after subsampling. -/
theorem phase_samples {s d : ℕ} (a : Fin s) (f g : Seq)
    (h : ∀ j, d+1 ≤ j → j ≤ 2*d+1 → f (a.val+s*j) = g (a.val+s*j)) :
    last d (phase d a f) = last d (phase d a g) :=
  samples _ _ _ (fun t ht => h (d+1+t) (by omega) (by omega))

theorem all_phases {I : Type} [Fintype I] {s d : ℕ} (hs : 0 < s) (f : I → Seq)
    (deg : ∀ i (a : Fin s), Degree d (phase d a (f i))) :
    (∃ N, ∀ t ≥ N, ∀ i, 0 ≤ f i t) ↔ ∀ i (a : Fin s), 0 ≤ last d (phase d a (f i)) := by
  constructor
  · rintro ⟨N,hN⟩ i a
    refine (eventual_iff (deg i a)).mp ⟨N,fun t ht => hN _ ?_ i⟩
    have u : d+1+t ≤ s*(d+1+t) := Nat.le_mul_of_pos_left _ hs
    omega
  · intro h
    classical
    choose m bound using fun p : I × Fin s => (eventual_iff (deg p.1 p.2)).mpr (h p.1 p.2)
    let M := ∑ p, m p
    refine ⟨s*(d+1+M),fun t ht i => ?_⟩
    let a : Fin s := ⟨t%s,Nat.mod_lt _ hs⟩
    have q : d+1+M ≤ t/s := (Nat.le_div_iff_mul_le hs).mpr (by rw [Nat.mul_comm]; exact ht)
    have small : m (i,a) ≤ M := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
    have b := bound (i,a) (t/s-(d+1)) (by omega)
    change 0 ≤ f i (t%s + s * (d+1+(t/s-(d+1)))) at b
    rw [Nat.add_sub_of_le (show d+1 ≤ t/s by omega), Nat.mod_add_div] at b
    exact b

end SLC.Concise.Differences
