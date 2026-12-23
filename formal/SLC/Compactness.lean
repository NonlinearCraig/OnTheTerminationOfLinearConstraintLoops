import SLC.Rows
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Order.WellQuasiOrder
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int

/-!
# Fixed-start compactness, Lemma 7

We use a monotone subsequence of prefix slacks instead of choosing a
representative for every minimal vector. Each needed slack is repaired
separately. The successor is kept fixed throughout the repair.
-/

namespace SLC.Rows

variable {d r : ℕ} (P : Rows d r)

private def delay (a : ℕ) (x : ℕ → Vec d) := fun t : ℕ => x (t-a)

private theorem delayed {x : ℕ → Vec d} (hx : x 0 = 0) (a t : ℕ) (i : Fin r) :
    P.val (delay a x) t i = if a ≤ t then P.val x (t-a) i else 0 := by
  unfold val delay
  split
  · rw [show t+1-a = t-a+1 by omega]
  · rw [show t-a = 0 by omega, show t+1-a = 0 by omega, hx]
    exact map_zero (P.lhs i)

def Homogeneous (n : ℕ) (x : ℕ → Vec d) : Prop :=
  x 0 = 0 ∧ ∀ t < n, ∀ i, 0 ≤ P.val x t i

/-- Rows in J. The time of a strict inequality must be independent of the horizon. -/
def Loose (i : Fin r) : Prop :=
  ∃ k : ℕ, ∀ n > k, ∃ x, P.Homogeneous n x ∧ 0 < P.val x k i

/-- A uniform delay after which each loose row can be repaired without
changing either of the first two states. -/
private theorem repair_time :
    ∃ s : ℕ, 2 ≤ s ∧ ∀ n t, s ≤ t → t < n → ∀ i, P.Loose i →
      ∃ v, P.Homogeneous n v ∧ v 1 = 0 ∧ 0 < P.val v t i := by
  classical
  have witness (i : Fin r) : ∃ k : ℕ, P.Loose i →
      ∀ n > k, ∃ x, P.Homogeneous n x ∧ 0 < P.val x k i := by
    by_cases h : P.Loose i
    · obtain ⟨k, hk⟩ := h
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun hi => (h hi).elim⟩
  choose k hk using witness
  refine ⟨Finset.univ.sup k + 2, by omega, ?_⟩
  intro n t hst ht i hi
  have hki : k i ≤ Finset.univ.sup k := Finset.le_sup (Finset.mem_univ i)
  let a := t - k i
  have ha : 2 ≤ a := by dsimp [a]; omega
  obtain ⟨x, ⟨hx, hval⟩, hpos⟩ := hk i hi (n-a) (by dsimp [a]; omega)
  refine ⟨delay a x, ⟨by simpa [delay] using hx, ?_⟩, ?_, ?_⟩
  · intro b hb j
    rw [P.delayed hx]
    split
    · exact hval _ (by omega) j
    · exact le_rfl
  · simpa only [delay, show 1-a = 0 by omega] using hx
  · rw [P.delayed hx, if_pos (by dsimp [a]; omega), show t-a = k i by dsimp [a]; omega]
    exact hpos

/-- For a prescribed prefix, a single finite length rules out positive
homogeneous slack on each rigid row of that prefix. -/
private theorem rigid_time (m : ℕ) :
    ∃ L ≥ m, ∀ x, P.Homogeneous L x →
      ∀ t < m, ∀ i, ¬ P.Loose i → P.val x t i = 0 := by
  classical
  have block (p : Fin m × Fin r) : ∃ n : ℕ, ¬ P.Loose p.2 →
      ∀ x, P.Homogeneous n x → P.val x p.1 p.2 ≤ 0 := by
    by_cases h : P.Loose p.2
    · exact ⟨0, fun hn => (hn h).elim⟩
    unfold Loose at h
    push Not at h
    obtain ⟨n, _, hn⟩ := h p.1
    exact ⟨n, fun _ => hn⟩
  choose n hn using block
  refine ⟨m + Finset.univ.sup n, by omega, ?_⟩
  intro x hx t ht i hi
  let p : Fin m × Fin r := (⟨t, ht⟩, i)
  have hp : n p ≤ Finset.univ.sup n := Finset.le_sup (Finset.mem_univ p)
  exact le_antisymm (hn p hi x ⟨hx.1, fun j hj => hx.2 j (by omega)⟩)
    (hx.2 t (by omega) i)

/-- Endpoints from zero subject only to the rigid equalities. -/
private def reach (n : ℕ) : Submodule ℤ (Vec d) where
  carrier := {z | ∃ x : ℕ → Vec d, x 0 = 0 ∧ x n = z ∧
    ∀ t < n, ∀ i, ¬ P.Loose i → P.val x t i = 0}
  zero_mem' := ⟨0, rfl, rfl, fun _ _ _ _ => P.val_zero _ _⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl, hx'⟩ ⟨y, hy, rfl, hy'⟩
    refine ⟨x + y, by simp [hx, hy], rfl, ?_⟩
    intro t ht i hi
    rw [P.val_add, hx' t ht i hi, hy' t ht i hi, add_zero]
  smul_mem' := by
    rintro c _ ⟨x, hx, rfl, hx'⟩
    refine ⟨c • x, by simp [hx], rfl, ?_⟩
    intro t ht i hi
    rw [P.val_smul, hx' t ht i hi, mul_zero]

private theorem stable : ∃ b : ℕ, ∀ m ≥ b, P.reach m = P.reach b := by
  have mono : Monotone P.reach := by
    intro n m hnm z hz
    obtain ⟨x, hx, he, hf⟩ := hz
    refine ⟨delay (m-n) x, by simpa [delay] using hx, ?_, ?_⟩
    · simpa only [delay, show m-(m-n) = n by omega] using he
    · intro t ht i hi
      rw [P.delayed hx]
      split
      · exact hf _ (by omega) i hi
      · rfl
  obtain ⟨b, hb⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian ℤ (Vec d)) ⟨P.reach, mono⟩
  exact ⟨b, fun m hm => (hb m hm).symm⟩

/-- Repair finitely many deficits one at a time. Every correction is
homogeneous on the whole horizon, so it preserves all previous repairs. -/
private theorem repair {n : ℕ} (x : ℕ → Vec d)
    (h : ∀ t < n, ∀ i, P.val x t i < P.rhs i →
      ∃ v, P.Homogeneous n v ∧ v 1 = 0 ∧ 0 < P.val v t i) :
    ∃ y, y 0 = x 0 ∧ y 1 = x 1 ∧ ∀ t < n, ∀ i, P.rhs i ≤ P.val y t i := by
  have fixset (S : Finset (Fin n × Fin r)) :
      ∃ y, y 0 = x 0 ∧ y 1 = x 1 ∧
        (∀ t < n, ∀ i, P.val x t i ≤ P.val y t i) ∧
        ∀ p ∈ S, P.rhs p.2 ≤ P.val y p.1 p.2 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨x, rfl, rfl, fun _ _ _ => le_rfl, by simp⟩
    | insert p S _ ih =>
      obtain ⟨y, h0, h1, hxy, hS⟩ := ih
      by_cases ok : P.rhs p.2 ≤ P.val y p.1 p.2
      · exact ⟨y, h0, h1, hxy, by simpa only [Finset.forall_mem_insert] using And.intro ok hS⟩
      obtain ⟨v, ⟨hv, hv'⟩, hv1, hpos⟩ := h p.1 p.1.isLt p.2
        (lt_of_le_of_lt (hxy _ p.1.isLt _) (lt_of_not_ge ok))
      let c := P.rhs p.2 - P.val y p.1 p.2
      have hc : 0 ≤ c := by unfold c; omega
      have hy (t : ℕ) (ht : t < n) (i : Fin r) :
          P.val y t i ≤ P.val (y + c • v) t i := by
        rw [P.val_add, P.val_smul]
        exact le_add_of_nonneg_right (mul_nonneg hc (hv' t ht i))
      refine ⟨y + c • v, by simp [hv, h0], by simp [hv1, h1],
        fun t ht i => (hxy t ht i).trans (hy t ht i), ?_⟩
      rw [Finset.forall_mem_insert]
      refine ⟨?_, fun q hq => (hS q hq).trans (hy _ q.1.isLt _)⟩
      rw [P.val_add, P.val_smul]
      have hc' : c ≤ c * P.val v p.1 p.2 := by
        simpa using Int.mul_le_mul_of_nonneg_left (show 1 ≤ P.val v p.1 p.2 by omega) hc
      unfold c at *
      omega
  obtain ⟨y, h0, h1, _, hall⟩ := fixset Finset.univ
  exact ⟨y, h0, h1, fun t ht i => hall (⟨t,ht⟩,i) (Finset.mem_univ _)⟩

/-- Replace the initial segment by a cheaper prefix u. The rigid correction
starts at time s and reaches x (s+b) - u (s+b) in b steps. -/
private theorem splice {s b n : ℕ} (hs : 2 ≤ s)
    (u x : ℕ → Vec d)
    (hu : ∀ t < s+b, ∀ i, P.rhs i ≤ P.val u t i)
    (hx : ∀ t < n, ∀ i, P.rhs i ≤ P.val x t i)
    (bridge : (x - u) (s+b) ∈ P.reach b)
    (loose : ∀ t, s ≤ t → t < n → ∀ i, P.Loose i →
      ∃ v, P.Homogeneous n v ∧ v 1 = 0 ∧ 0 < P.val v t i) :
    ∃ y, y 0 = u 0 ∧ y 1 = u 1 ∧ ∀ t < n, ∀ i, P.rhs i ≤ P.val y t i := by
  obtain ⟨w, hw, hw', heq⟩ := bridge
  let mid := u + delay s w
  let a := fun t => if t < s+b then mid t else x t
  have left (t : ℕ) (ht : t ≤ s+b) : a t = mid t := by
    unfold a
    split
    · rfl
    · obtain rfl : t = s+b := by omega
      simp [mid, delay, hw']
  have right (t : ℕ) (ht : s+b ≤ t) : a t = x t := if_neg (by omega)
  have first (t : ℕ) (ht : t ≤ s) : a t = u t := by
    rw [left t (by omega)]
    simp [mid, delay, Nat.sub_eq_zero_of_le ht, hw]
  have can (t : ℕ) (ht : t < n) (i : Fin r) (deficit : P.val a t i < P.rhs i) :
      ∃ v, P.Homogeneous n v ∧ v 1 = 0 ∧ 0 < P.val v t i := by
    by_cases htm : t < s+b
    · have ed : P.val a t i = P.val mid t i := by
        unfold val
        rw [left t htm.le, left (t+1) htm]
      rw [ed, show mid = u + delay s w from rfl, P.val_add, P.delayed hw] at deficit
      have good := hu t htm i
      split at deficit
      · rename_i hst
        apply loose t hst ht i
        by_contra hi
        rw [heq _ (by omega) i hi] at deficit
        omega
      · omega
    · have ed : P.val a t i = P.val x t i := by
        unfold val
        rw [right t (by omega), right (t+1) (by omega)]
      rw [ed] at deficit
      exact (not_lt_of_ge (hx t ht i) deficit).elim
  obtain ⟨y, h0, h1, hy⟩ := P.repair a can
  exact ⟨y, h0.trans (first 0 (by omega)), h1.trans (first 1 (by omega)), hy⟩

/-- Even though a point can have infinitely many successors, at least one
successor still supports paths of every finite length. -/
theorem deep_successor (z : Vec d) (hz : Deep P.Step z) :
    ∃ w, P.Step z w ∧ Deep P.Step w := by
  obtain ⟨s, hs, loose⟩ := P.repair_time
  obtain ⟨b, hb⟩ := P.stable
  obtain ⟨L, hL, rigid⟩ := P.rigid_time (s+b)
  have paths (j : ℕ) : ∃ x, x 0 = z ∧
      ∀ t < L+j, ∀ i, P.rhs i ≤ P.val x t i := hz (L+j)
  choose x start good using paths
  -- Dickson's lemma on the L × r prefix of nonnegative integer slacks.
  let slack : ℕ → Fin L → Fin r → ℕ :=
    fun j t i => (P.val (x j) t i - P.rhs i).toNat
  obtain ⟨g, hg⟩ := wellQuasiOrdered_le.exists_monotone_subseq slack
  let u := x (g 0)
  have hu (t : ℕ) (ht : t < L) (i : Fin r) : P.rhs i ≤ P.val u t i :=
    good (g 0) t (by omega) i
  refine ⟨u 1, ?_, ?_⟩
  · have h0 : u 0 = z := start _
    rw [← h0]
    exact hu 0 (by omega)
  intro n
  let a := x (g n)
  have hom : P.Homogeneous L (a-u) := by
    refine ⟨by simp [a, u, start], ?_⟩
    intro t ht i
    rw [P.val_sub]
    have cmp := hg 0 n (Nat.zero_le n) ⟨t,ht⟩ i
    change (P.val u t i - P.rhs i).toNat ≤ (P.val a t i - P.rhs i).toNat at cmp
    have ga : P.rhs i ≤ P.val a t i := good (g n) t (by omega) i
    omega
  have endpoint : (a-u) (s+b) ∈ P.reach (s+b) :=
    ⟨a-u, hom.1, rfl, rigid _ hom⟩
  rw [hb (s+b) (by omega)] at endpoint
  obtain ⟨y, _, h1, hy⟩ := P.splice hs u a
    (fun t ht => hu t (ht.trans_le hL)) (good (g n)) endpoint (loose _)
  have hn : n ≤ g n := g.strictMono.id_le n
  exact ⟨fun t => y (t+1), h1, fun t ht => hy (t+1) (by omega)⟩

theorem fixed_start (z : Vec d) : RunFrom P.Step z ↔ Deep P.Step z :=
  ⟨run_deep _, run_of_progress _ _ P.deep_successor z⟩

theorem nontermination_iff :
    Nontermination P.Step ↔ ∃ z, ∀ n, PathFrom P.Step z n :=
  exists_congr P.fixed_start

end SLC.Rows
