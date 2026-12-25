import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equations at prescribed times, the quadratic clock in Lemma 53

Only sources are tested. The half-step path uses scale 4H so that the
construction works over ordered rings as well as over both fields.
-/

namespace SLC.TimedRows

/-- A path with exactly n edges and an unrestricted initial point. -/
def Path {X : Type} (edge : X → X → Prop) (n : ℕ) : Prop :=
  ∃ w : ℕ → X, ∀ j < n, edge (w j) (w (j+1))

def Runtime {X : Type} (edge : X → X → Prop) (n : ℕ) : Prop :=
  Path edge n ∧ ∀ m, Path edge m → m ≤ n

structure Clock (K : Type) where
  h : K
  p : K
  q : K

namespace Clock

variable {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

def tick (c : Clock K) : Clock K := ⟨c.h, c.p+c.h, c.q+2*c.p+c.h⟩

def valid (k : ℕ) (c : Clock K) : Prop :=
  1 ≤ c.h ∧ 0 ≤ c.p ∧ c.p ≤ k*c.h ∧ 0 ≤ c.q ∧ c.q ≤ k*c.p

def slack (e : ℕ) (c : Clock K) : K :=
  c.q - 2*(e : K)*c.p + (e : K)^2*c.h

def full (h : K) (j : ℕ) : Clock K := ⟨h, j*h, (j : K)^2*h⟩

def half (H : K) (j : ℕ) : Clock K :=
  ⟨4*H, 2*(2*(j : K)+1)*H, (2*(j : K)+1)^2*H⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem full_tick (h : K) (j : ℕ) : full h (j+1) = tick (full h j) := by
  simp only [full,tick,Clock.mk.injEq,Nat.cast_succ]
  exact ⟨trivial,by ring,by ring⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem half_tick (H : K) (j : ℕ) : half H (j+1) = tick (half H j) := by
  simp only [half,tick,Clock.mk.injEq,Nat.cast_succ]
  exact ⟨trivial,by ring,by ring⟩

theorem full_valid {h : K} (hh : 1 ≤ h) {k j : ℕ} (hj : j ≤ k) :
    valid k (full h j) := by
  have h₀ : 0 ≤ h := le_trans zero_le_one hh
  have jk : (j : K) ≤ k := by exact_mod_cast hj
  have jp := mul_nonneg (Nat.cast_nonneg (α := K) j) h₀
  refine ⟨hh,jp,mul_le_mul_of_nonneg_right jk h₀,mul_nonneg (sq_nonneg _) h₀,?_⟩
  change (j : K)^2*h ≤ k*(j*h)
  rw [sq,mul_assoc]
  exact mul_le_mul_of_nonneg_right jk jp

theorem half_valid {H : K} (hH : 1 ≤ H) {k j : ℕ} (hj : j < k) :
    valid k (half H j) := by
  have h₀ : 0 ≤ H := le_trans zero_le_one hH
  have jk : (j : K) + 1 ≤ k := by exact_mod_cast hj
  have h₁ : 0 ≤ 2*(j : K)+1 := by linarith [Nat.cast_nonneg (α := K) j]
  have h₂ : 2*(j : K)+1 ≤ 2*(k : K) := by linarith
  simp only [valid,half]
  refine ⟨by linarith, mul_nonneg (mul_nonneg (by norm_num) h₁) h₀, ?_,
    mul_nonneg (sq_nonneg _) h₀, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_right h₂ h₀]
  · linarith only [mul_le_mul_of_nonneg_right h₂ (mul_nonneg h₁ h₀)]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem full_slack (h : K) (j e : ℕ) :
    slack e (full h j) = ((j : K)-e)^2*h := by
  simp only [slack,full]
  ring

private theorem square_one {u : K} (hu : 1 ≤ u ∨ u ≤ -1) : 1 ≤ u^2 := by
  rcases hu with h | h
  · exact one_le_pow₀ h
  · rw [← neg_sq]
    exact one_le_pow₀ (by linarith)

theorem off_time {h : K} (hh : 1 ≤ h) {j e : ℕ} (hne : j ≠ e) :
    h ≤ slack e (full h j) := by
  rw [full_slack]
  apply le_mul_of_one_le_left (le_trans zero_le_one hh)
  apply square_one
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have lt : (j : K)+1 ≤ e := by exact_mod_cast hlt
    right
    linarith
  · have gt : (e : K)+1 ≤ j := by exact_mod_cast hgt
    left
    linarith

theorem half_slack {H : K} (hH : 1 ≤ H) (j e : ℕ) :
    H ≤ slack e (half H j) := by
  have eq : slack e (half H j) = (2*(j : K)+1-2*(e : K))^2*H := by
    simp only [slack,half]
    ring
  rw [eq]
  apply le_mul_of_one_le_left (le_trans zero_le_one hH)
  apply square_one
  rcases le_or_gt e j with le | lt
  · have le' : (e : K) ≤ j := by exact_mod_cast le
    left
    linarith
  · have lt' : (j : K)+1 ≤ e := by exact_mod_cast lt
    right
    linarith

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem trace {n : ℕ} {w : ℕ → Clock K} (step : ∀ j < n, w (j+1) = tick (w j))
    {t : ℕ} (ht : t ≤ n) :
    (w t).h = (w 0).h ∧ (w t).p = (w 0).p+t*(w 0).h ∧
    (w t).q = (w 0).q+2*(t : K)*(w 0).p+(t : K)^2*(w 0).h := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨hh,hp,hq⟩ := ih (by omega)
    rw [step t ht]
    simp only [tick,hh,hp,hq,Nat.cast_succ]
    exact ⟨trivial,by ring,by ring⟩

/-- The free start is determined on any full-length path. -/
theorem forced {k : ℕ} {w : ℕ → Clock K} (g : ∀ j ≤ k, valid k (w j))
    (s : ∀ j < k, w (j+1) = tick (w j)) {j : ℕ} (hj : j ≤ k) :
    w j = full (w 0).h j := by
  obtain ⟨_,hp,_,hq,hq'⟩ := g 0 (by omega)
  obtain ⟨hh,hpk,_⟩ := trace s (t := k) le_rfl
  have last := (g k le_rfl).2.2.1
  rw [hh,hpk] at last
  have p0 : (w 0).p = 0 := by linarith
  rw [p0,mul_zero] at hq'
  have q0 := le_antisymm hq' hq
  obtain ⟨a,b,c⟩ := trace s hj
  rw [p0,zero_add] at b
  rw [p0,q0,mul_zero,zero_add,zero_add] at c
  change w j = ⟨_,_,_⟩
  rw [← b,← c,← a]

theorem upper {k n : ℕ} {w : ℕ → Clock K} (g : ∀ j < n, valid k (w j))
    (s : ∀ j < n, w (j+1) = tick (w j)) : n ≤ k+1 := by
  by_contra! h
  obtain ⟨hh,hp,_⟩ := g 0 (by omega)
  obtain ⟨a,b,_⟩ := trace s h.le
  have last := (g (k+1) h).2.2.1
  rw [a,b,Nat.cast_succ] at last
  linarith

end Clock

section Scheduled

variable {K D R : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
  (k : ℕ) (next : D → D) (time : R → ℕ) (test : R → D → K)

/-- The data-only problem, before adjoining the clock. -/
def Scheduled : Prop :=
  ∃ u : ℕ → D, (∀ j < k+1, u (j+1) = next (u j)) ∧ ∀ r, test r (u (time r)) ≤ 0

def clocked (s t : Clock K × D) : Prop :=
  s.1.valid k ∧ (∀ r, test r s.2 ≤ s.1.slack (time r)) ∧
  t.1 = s.1.tick ∧ t.2 = next s.2

theorem clocked_upper {m : ℕ} (h : Path (clocked k next time test) m) : m ≤ k+1 := by
  obtain ⟨w,e⟩ := h
  exact Clock.upper (w := fun j => (w j).1) (fun j hj => (e j hj).1)
    (fun j hj => (e j hj).2.2.1)

theorem scheduled_of_path (ht : ∀ r, time r ≤ k)
    (h : Path (clocked k next time test) (k+1)) : Scheduled k next time test := by
  obtain ⟨w,e⟩ := h
  refine ⟨fun j => (w j).2,fun j hj => (e j hj).2.2.2,fun r => ?_⟩
  have eq := Clock.forced (k := k) (w := fun j => (w j).1)
    (fun j hj => (e j (by omega)).1) (fun j hj => (e j (by omega)).2.2.1) (ht r)
  have h := (e (time r) (Nat.lt_succ_of_le (ht r))).2.1 r
  simpa only [eq,Clock.full_slack,sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul] using h

variable [Fintype R]

private theorem common_scale (u : ℕ → D) :
    ∃ H : K, 1 ≤ H ∧ ∀ j ≤ k, ∀ r, test r (u j) ≤ H := by
  let v (j : ℕ) := ∑ r, max 0 (test r (u j))
  have positive (j : ℕ) : 0 ≤ v j := Finset.sum_nonneg fun _ _ => le_max_left _ _
  let b := ∑ j ∈ Finset.range (k+1), v j
  have nn : 0 ≤ b := Finset.sum_nonneg fun j _ => positive j
  refine ⟨1+b,le_add_of_nonneg_right nn,fun j hj r => ?_⟩
  have small : test r (u j) ≤ v j :=
    (le_max_right _ _).trans (Finset.single_le_sum
      (f := fun r => max 0 (test r (u j))) (fun _ _ => le_max_left _ _) (Finset.mem_univ r))
  have large : v j ≤ b := Finset.single_le_sum (f := v) (fun i _ => positive i)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  exact small.trans (large.trans (le_add_of_nonneg_left zero_le_one))

theorem path_of_scheduled (h : Scheduled k next time test) :
    Path (clocked k next time test) (k+1) := by
  obtain ⟨u,s,g⟩ := h
  obtain ⟨H,hH,b⟩ := common_scale k test u
  refine ⟨fun j => (Clock.full H j,u j), fun j hj => ⟨Clock.full_valid hH (by omega),
    fun r => ?_, Clock.full_tick _ _, s j hj⟩⟩
  change test r (u j) ≤ Clock.slack (time r) (Clock.full H j)
  by_cases eq : j = time r
  · rw [eq,Clock.full_slack,sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul]
    exact g r
  · exact (b j (by omega) r).trans (Clock.off_time hH eq)

/-- The half-integer shift leaves a whole unit H of slack at every test.
Taking the data path at a fixed point gives k edges for every input. -/
theorem half_path {z : D} (fixed : next z = z) :
    Path (clocked k next time test) k := by
  obtain ⟨H,hH,b⟩ := common_scale k test (fun _ => z)
  exact ⟨fun j => (Clock.half H j,z),fun j hj => ⟨Clock.half_valid hH hj,
    fun r => (b j hj.le r).trans (Clock.half_slack hH j _), Clock.half_tick _ _, fixed.symm⟩⟩

end Scheduled

end SLC.TimedRows
