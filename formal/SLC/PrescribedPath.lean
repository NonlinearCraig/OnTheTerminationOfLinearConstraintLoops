import SLC.Bellman
import SLC.Paths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prescribing the longest path (Lemma 47)

The clock is a field coordinate and may start anywhere in the box.
A path of full length forces its initial value, hence also the initial
mass. The final comparison is the only one that can bind.
-/
namespace SLC.PrescribedPath
open Bellman

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {r : ℕ}

structure State (K : Type) (r : ℕ) where
  x : V K r
  m : V K r
  time : K

variable (A : Model K r) (v μ : V K r) (i : Fin r) (H : ℕ)
    {s z : State K r} {n : ℕ}

def guard (z : State K r) : Prop :=
  0 ≤ z.time ∧ z.time ≤ (H : K) ∧
  (∀ j, v j - z.time ≤ z.x j) ∧ (∀ j, μ j - z.time ≤ z.m j) ∧
  z.x i ≤ dot z.m v + H - z.time

def Edge (s z : State K r) : Prop :=
  Q A s.x s.m z.x z.m ∧ z.time = s.time + 1 ∧ guard v μ i H s ∧ guard v μ i H z

theorem drop (h : Edge A v μ i H s z) :
    0 ≤ (H : K) - s.time ∧ (H : K) - s.time - (H - z.time) = 1 :=
  ⟨sub_nonneg.mpr h.2.2.1.2.1,by rw [h.2.1]; ring⟩

theorem bounded (h : Edge A v μ i H s z) :
    ∀ y ∈ [s,z], 0 ≤ y.time ∧ y.time ≤ (H : K) ∧
      ∀ j, (0 ≤ y.x j ∧ y.x j ≤ 1) ∧ (0 ≤ y.m j ∧ y.m j ≤ 1) := by
  have nice (y : State K r) (k : Cube y.x ∧ Mass y.m) (g : guard v μ i H y) :
      0 ≤ y.time ∧ y.time ≤ (H : K) ∧ ∀ j,
        (0 ≤ y.x j ∧ y.x j ≤ 1) ∧ (0 ≤ y.m j ∧ y.m j ≤ 1) :=
    ⟨g.1,g.2.1,fun j => ⟨k.1 j,k.2.1 j,(Finset.single_le_sum
      (fun q _ => k.2.1 q) (Finset.mem_univ j)).trans k.2.2⟩⟩
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl | rfl
  · exact nice _ h.1.src h.2.2.1
  · exact nice _ h.1.dst h.2.2.2

def accept := ((F A)^[H] v) i ≤ dot μ ((F A)^[H] v)

theorem necessary (hm : Prob μ) (h : PathFrom (Edge A v μ i H) z n) :
    n ≤ H ∧ (n = H → 0 < H → accept A v μ i H) := by
  obtain ⟨u,_,run⟩ := h
  by_cases pos : 0 < n
  · have clk (j : ℕ) (hj : j ≤ n) : (u j).time = (u 0).time + j := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [(run j hj).2.1,ih (by omega),Nat.cast_succ,add_assoc]
    have g₀ := (run 0 pos).2.2.1
    have g : guard v μ i H (u n) := by
      have g' := (run (n-1) (by omega)).2.2.2
      rwa [Nat.sub_add_cancel pos] at g'
    have bound : (n : K) ≤ H := by linarith only [clk n le_rfl,g₀.1,g.2.1]
    refine ⟨Nat.cast_le.mp bound,?_⟩
    rintro rfl _
    have zero : (u 0).time = 0 := by linarith only [clk n le_rfl,g₀.1,g.2.1]
    have eq : (u n).time = n := by rw [clk n le_rfl,zero,zero_add]
    have xv : v ≤ (u 0).x := fun j => by simpa only [zero,sub_zero] using g₀.2.2.1 j
    have mu : μ ≤ (u 0).m := fun j => by simpa only [zero,sub_zero] using g₀.2.2.2.1 j
    obtain ⟨hx,hy⟩ := sandwich A (x := fun k => (u k).x) (m := fun k => (u k).m)
      (j := n) (fun j hj => (run j hj).1) xv (hm.eq (run 0 pos).1.src.2 mu)
    exact (hx i).trans ((show (u n).x i ≤ dot (u n).m v by
      simpa only [eq,add_sub_cancel_right] using g.2.2.2.2).trans hy)
  · exact ⟨by omega,fun e hp => by omega⟩

theorem sufficient (hv : Cube v) (hm : Prob μ) (len : n ≤ H)
    (full : n = H → accept A v μ i H) : ∃ z, PathFrom (Edge A v μ i H) z n := by
  obtain ⟨x,m,x₀,m₀,path,box,xf,mf⟩ := attain A hv hm n
  let u := fun j : ℕ => (⟨x j,m j,j⟩ : State K r)
  have guards (j : ℕ) (hj : j ≤ n) : guard v μ i H (u j) := by
    have le := hj.trans len
    obtain ⟨hx,hy⟩ := box j hj
    refine ⟨Nat.cast_nonneg _,Nat.cast_le.mpr le,?_,?_,?_⟩
    · intro a
      change v a - (j:K) ≤ x j a
      by_cases e : j = 0
      · simp [e,x₀]
      have one : (1 : K) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
      linarith only [one,(hv a).2,(hx a).1]
    · intro a
      change μ a - (j:K) ≤ m j a
      by_cases e : j = 0
      · simp [e,m₀]
      have one : (1 : K) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
      linarith only [one,hm.le_one a,hy.1 a]
    · change x j i ≤ dot (m j) v + (H : K) - j
      rcases le.eq_or_lt with eq | lt
      · have same : n = H := by omega
        have last := full same
        subst j
        subst n
        rw [add_sub_cancel_right,xf,mf]
        exact last
      · have diff : (j : K)+1 ≤ H := by exact_mod_cast (show j+1 ≤ H from lt)
        linarith only [diff,(hx i).2,dot_nonneg hy hv]
  exact ⟨u 0,u,rfl,fun j hj => ⟨path j hj,Nat.cast_succ j,guards j hj.le,guards _ hj⟩⟩

open scoped Classical in
theorem lemma47 (hv : Cube v) (hm : Prob μ) (hH : 2 ≤ H) (n : ℕ) :
    (∃ z, PathFrom (Edge A v μ i H) z n) ↔ n ≤ (if accept A v μ i H then H else H-1) := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨le,last⟩ := necessary A v μ i H hm h
    split
    · exact le
    · rename_i bad
      have ne : n ≠ H := fun e => bad (last e (by omega))
      omega
  · intro h
    apply sufficient A v μ i H hv hm
    · split at h <;> omega
    · intro e
      split at h
      · assumption
      · omega

end SLC.PrescribedPath
