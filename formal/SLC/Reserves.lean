import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import SLC.Pulses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite reserves for the nonhalting-input direction of Lemma 10.

The sequence of planned integer displacements is fixed *before* choosing
the reserves. Rounds are numbered from 1. Prefix 0 and the full length
are included in each round. The first part works directly with the four
growth and loss bounds in §3. The second part derives these bounds from
the capacity, timing, waiting and charge assumptions of that schedule.
-/

namespace SLC.Reserves

open Finset

/-- Net changes of rounds strictly before round i. -/
def previous (d : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ j ∈ range (i - 1), d (j + 1)

lemma previous_succ (d : ℕ → ℤ) {i : ℕ} (hi : 1 ≤ i) :
    previous d (i + 1) = previous d i + d i := by
  unfold previous
  rw [show i + 1 - 1 = i - 1 + 1 by omega, sum_range_succ, Nat.sub_add_cancel hi]

/-- Up to T, pay even the largest possible loss T times. From T onwards
one complete round replenishes the increase in the required reserve. -/
private lemma buffer (d need : ℕ → ℤ) (T : ℕ) (ht : 1 ≤ T)
    (mono : Monotone need) (hn : 0 ≤ need T)
    (early : ∀ i, 1 ≤ i → -need i ≤ d i)
    (late : ∀ i, T ≤ i → need (i + 1) ≤ need i + d i)
    (i : ℕ) (hi : 1 ≤ i) :
    need i ≤ (T : ℤ) * need T + previous d i := by
  have start (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ T) :
      need j ≤ (T : ℤ) * need T + previous d j := by
    have hsum : (∑ _k ∈ range (j - 1), -need T) ≤ previous d j := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' := mem_range.mp hk
      exact (neg_le_neg (mono (show k + 1 ≤ T by omega))).trans (early _ (by omega))
    rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_sub hj, Nat.cast_one] at hsum
    have hle : (j : ℤ) * need T ≤ (T : ℤ) * need T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj') hn
    linarith only [hsum, hle, mono hj']
  rcases le_total i T with h | h
  · exact start i hi h
  · induction i, h using Nat.le_induction with
    | base => exact start T ht le_rfl
    | succ j hj ih =>
      rw [previous_succ d (ht.trans hj)]
      linarith only [late j hj, ih (ht.trans hj)]

/-- `change i j` is the signed displacement through prefix j of round i.
`Safe` checks the single initial reserve at every such observation. -/
def Safe (reserve : ℤ) (len : ℕ → ℕ) (change : ℕ → ℕ → ℤ) : Prop :=
  0 ≤ reserve ∧ ∀ i, 1 ≤ i → ∀ j, j ≤ len i →
    0 ≤ reserve + previous (fun t => change t (len t)) i + change i j

def budgetReserve (K : ℕ) : ℤ := 3 * (K : ℤ) * 189 ^ 7
def positionReserve (K : ℕ) : ℤ := 5 * (K : ℤ) * (20 * K + 1 : ℤ) ^ 8

private lemma budget_step (i : ℕ) (hi : 189 ≤ i) :
    3 * ((i : ℤ) + 1) ^ 6 ≤ 4 * (i : ℤ) ^ 6 := by
  have h : (189 : ℤ) ≤ i := by exact_mod_cast hi
  have h1 : (1 : ℤ) ≤ i := by omega
  have hp (k : ℕ) (hk : k ≤ 5) : (i : ℤ) ^ k ≤ (i : ℤ) ^ 5 := pow_le_pow_right₀ h1 hk
  have ht := mul_le_mul_of_nonneg_right h (show 0 ≤ (i : ℤ) ^ 5 by positivity)
  linarith only [ht, hp 0 (by decide), hp 1 (by decide), hp 2 (by decide),
    hp 3 (by decide), hp 4 (by decide)]

theorem budget_safe {K : ℕ} {len : ℕ → ℕ} {u : ℕ → ℕ → ℤ}
    (net : ∀ i, 1 ≤ i → (K : ℤ) * i ^ 6 ≤ u i (len i))
    (loss : ∀ i, 1 ≤ i → ∀ j, j ≤ len i → -(3 * (K : ℤ) * i ^ 6) ≤ u i j) :
    Safe (budgetReserve K) len u := by
  let d (i : ℕ) := u i (len i)
  let need (i : ℕ) := 3 * (K : ℤ) * i ^ 6
  have hm : Monotone need := fun a b h =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h) _)
      (by positivity)
  have hl (i : ℕ) (hi : 189 ≤ i) : need (i+1) ≤ need i + d i := by
    have h := mul_le_mul_of_nonneg_left (budget_step i hi) (Nat.cast_nonneg (α := ℤ) K)
    unfold need d
    rw [Nat.cast_succ]
    linarith only [h, net i (by omega)]
  refine ⟨by unfold budgetReserve; positivity, ?_⟩
  intro i hi j hj
  have h := buffer d need 189 (by decide) hm (by unfold need; positivity)
    (fun t ht => loss t ht _ le_rfl) hl i hi
  unfold need d at h
  unfold budgetReserve
  norm_num at h ⊢
  linarith only [h, loss i hi j hj]

private lemma position_step (K i : ℕ) (hi : 20 * K + 1 ≤ i) :
    5 * (K : ℤ) * ((i : ℤ) + 1) ^ 7 ≤ 36 * (i : ℤ) ^ 8 := by
  have h : (20 : ℤ) * K + 1 ≤ i := by exact_mod_cast hi
  have hp := pow_le_pow_left₀ (show 0 ≤ (i : ℤ) + 1 by positivity)
    (show (i : ℤ) + 1 ≤ 2 * i by omega) 7
  have hp' := mul_le_mul_of_nonneg_left hp (show 0 ≤ 5 * (K : ℤ) by positivity)
  have hl := mul_le_mul_of_nonneg_right (show 640 * (K : ℤ) ≤ 36 * i by omega)
    (show 0 ≤ (i : ℤ) ^ 7 by positivity)
  linarith only [hp', hl]

theorem position_safe {K : ℕ} {len : ℕ → ℕ} {z : ℕ → ℕ → ℤ}
    (net : ∀ i : ℕ, 1 ≤ i → 36 * (i : ℤ) ^ 8 - 5 * K * (i : ℤ) ^ 7 ≤ z i (len i))
    (loss : ∀ i, 1 ≤ i → ∀ j, j ≤ len i → -(5 * (K : ℤ) * i ^ 7) ≤ z i j) :
    Safe (positionReserve K) len z := by
  let d (i : ℕ) := z i (len i)
  let need (i : ℕ) := 5 * (K : ℤ) * i ^ 7
  have hm : Monotone need := fun a b h =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h) _)
      (by positivity)
  have hl (i : ℕ) (hi : 20 * K + 1 ≤ i) : need (i+1) ≤ need i + d i := by
    unfold need d
    rw [Nat.cast_succ]
    linarith only [position_step K i hi, net i (by omega)]
  refine ⟨by unfold positionReserve; positivity, ?_⟩
  intro i hi j hj
  have h := buffer d need (20 * K + 1) (by omega) hm (by unfold need; positivity)
    (fun t ht => loss t ht _ le_rfl) hl i hi
  unfold need d at h
  unfold positionReserve
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h
  linarith only [h, loss i hi j hj]

/-- The quantifier over reserves precedes both rounds and prefixes.
The two budgets can even start at the same value. -/
theorem initial_reserves {K : ℕ} {len : ℕ → ℕ}
    {u : Bool → ℕ → ℕ → ℤ} {z : ℕ → ℕ → ℤ}
    (unet : ∀ b i, 1 ≤ i → (K : ℤ) * i ^ 6 ≤ u b i (len i))
    (uloss : ∀ b i, 1 ≤ i → ∀ j, j ≤ len i → -(3 * (K : ℤ) * i ^ 6) ≤ u b i j)
    (znet : ∀ i : ℕ, 1 ≤ i → 36 * (i : ℤ) ^ 8 - 5 * K * (i : ℤ) ^ 7 ≤ z i (len i))
    (zloss : ∀ i, 1 ≤ i → ∀ j, j ≤ len i → -(5 * (K : ℤ) * i ^ 7) ≤ z i j) :
    ∃ U Z : ℤ, (∀ b, Safe U len (u b)) ∧ Safe Z len z :=
  ⟨budgetReserve K, positionReserve K, fun b => budget_safe (unet b) (uloss b),
    position_safe znet zloss⟩

/-! ## Deriving the bounds for the prescribed schedule -/

open SLC.Pulses

def scale (p e r : ℕ) : ℕ := 20 + 6 * e + 6 * p + 2 * r
def constantK (p e r : ℕ) : ℕ := 19 * (28 + 3 * r) * scale p e r ^ 6

theorem capacity_bounds (p e r i s : ℕ) (hi : 1 ≤ i) (hs : s ≤ 2*e + p + i) :
    4 ≤ capacity p e i s r ∧ i ≤ capacity p e i s r ∧
    capacity p e i s r ≤ scale p e r * i := by
  have h := Nat.mul_le_mul_left (14 + 6*e + 6*p + 2*r) hi
  unfold capacity scale
  rw [show 20 + 6*e + 6*p + 2*r = (14 + 6*e + 6*p + 2*r) + 6 by omega,
    Nat.add_mul, Nat.mul_one] at *
  omega

theorem duration_bounds {n : ℕ} (hn : 4 ≤ n) :
    6 * n ^ 4 ≤ duration n ∧ duration n ≤ 9 * n ^ 4 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [duration_eq]
  constructor
  · convert Nat.le_add_right (6 * (4 + k) ^ 4)
      (8 * (4+k)^3 + 8 * (4+k)^2 + 4 * (4+k)) using 1
    ring
  · apply Nat.le.intro (k := (4+k) * (3*k^3 + 28*k^2 + 72*k + 28))
    ring

def growing (n : ℕ) := ∑ j ∈ range (n - 4), (j + 4)
def nonwaiting (n : ℕ) := 9 + growing n + 2 * duration n + 3 * n

theorem nonwaiting_bound {n : ℕ} (hn : 4 ≤ n) :
    nonwaiting n ≤ 19 * n ^ 4 := by
  have hg : growing n ≤ n ^ 2 := by
    calc
      _ ≤ ∑ _j ∈ range (n - 4), n := by
        apply Finset.sum_le_sum
        intro j hj
        have := mem_range.mp hj
        omega
      _ = (n - 4) * n := by simp
      _ ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right n (Nat.sub_le _ _)
  have ha : 9 + n ^ 2 + 3 * n ≤ n ^ 4 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    apply Nat.le.intro (k := k^4 + 16*k^3 + 95*k^2 + 245*k + 219)
    ring
  unfold nonwaiting
  have := (duration_bounds hn).2
  omega

/-- The four clocks, two quotas together, and r register pairs. -/
theorem weight_bound {n r : ℕ} (hn : 4 ≤ n)
    (x : ℕ → ℕ) (quota : ℕ) (reg : ℕ → ℕ)
    (hx : ∀ j < 4, x j ≤ 2 * n ^ 2) (hq : quota ≤ n) (hr : ∀ j < r, reg j ≤ n) :
    (∑ j ∈ range 4, x j) + quota + (∑ j ∈ range r, reg j) ≤ (9 + r) * n ^ 2 := by
  have hv : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ (by omega)
  have h₁ : (∑ j ∈ range 4, x j) ≤ ∑ _j ∈ range 4, 2 * n ^ 2 :=
    Finset.sum_le_sum fun j hj => hx j (mem_range.mp hj)
  have h₂ : (∑ j ∈ range r, reg j) ≤ ∑ _j ∈ range r, n ^ 2 :=
    Finset.sum_le_sum fun j hj => (hr j (mem_range.mp hj)).trans hv
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_id] at h₁ h₂
  rw [add_mul]
  omega

theorem cost_bound {p e r i n : ℕ} (hn : 4 ≤ n) (hi : n ≤ scale p e r * i) :
    nonwaiting n * (1 + 3 * ((9+r) * n^2)) ≤ constantK p e r * i ^ 6 := by
  have ha : 1 ≤ n^2 := one_le_pow₀ (by omega)
  have hb : 1 + 3 * ((9+r) * n^2) ≤ (28+3*r) * n^2 := by
    rw [Nat.add_mul 9, Nat.add_mul 28, Nat.mul_assoc 3]
    omega
  calc
    _ ≤ 19 * n ^ 4 * ((28 + 3*r) * n^2) := Nat.mul_le_mul (nonwaiting_bound hn) hb
    _ = 19 * (28 + 3*r) * n^6 := by ring
    _ ≤ 19 * (28 + 3*r) * (scale p e r * i) ^ 6 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _)
    _ = _ := by unfold constantK; ring

/-- The data supplied by simulations of successively longer prefixes.
The weights W refer only to nonwaiting edges, in their order of execution.
No hypothesis about a reserve or its nonnegativity occurs here. -/
structure Schedule where
  p : ℕ
  e : ℕ
  r : ℕ
  s : ℕ → ℕ
  W : ℕ → ℕ → ℕ

namespace Schedule
variable (a : Schedule)

def n (i : ℕ) := capacity a.p a.e i (a.s i) a.r
def K := constantK a.p a.e a.r
def waits (i : ℕ) := 2 * a.K * i^6
def pre (i : ℕ) := a.waits i + 8 + growing (a.n i)
def post (i : ℕ) := 3 * a.n i + a.waits i
def pulse (i : ℕ) := word (a.pre i) (duration (a.n i)) (a.post i)
def len (i : ℕ) := (a.pulse i).length

structure Valid : Prop where
  clearing : ∀ i, 1 ≤ i → a.s i ≤ 2 * a.e + a.p + i
  weight : ∀ i, 1 ≤ i → ∀ j < nonwaiting (a.n i), a.W i j ≤ (9 + a.r) * (a.n i)^2

theorem len_eq (i : ℕ) :
    a.len i = nonwaiting (a.n i) + 2 * a.waits i := by
  unfold len pulse pre post nonwaiting
  rw [word_length]
  omega

variable {a}

theorem Valid.capacity (h : a.Valid) {i : ℕ} (hi : 1 ≤ i) :
    4 ≤ a.n i ∧ i ≤ a.n i ∧ a.n i ≤ scale a.p a.e a.r * i :=
  capacity_bounds _ _ _ _ _ hi (h.clearing i hi)

theorem Valid.len_bound (h : a.Valid) {i : ℕ} (hi : 1 ≤ i) : a.len i ≤ 5 * a.K * i ^ 6 := by
  obtain ⟨hn, _, hc⟩ := h.capacity hi
  have h₁ : nonwaiting (a.n i) ≤ a.K * i^6 :=
    (Nat.le_mul_of_pos_right _ (show 0 < 1 + 3 * ((9 + a.r) * a.n i ^ 2) by omega)).trans
      (cost_bound (r := a.r) hn hc)
  rw [len_eq, waits]
  linarith only [h₁]

variable (a)

/-- The waits at Q start one nonwaiting edge before the end of the round,
since the return edge is still to be taken. -/
def pDone (i j : ℕ) := min j (a.waits i)
def qDone (i j : ℕ) := min (j - (a.waits i + nonwaiting (a.n i) - 1)) (a.waits i)
def active (i j : ℕ) := j - a.pDone i j - a.qDone i j
def charge (i j : ℕ) := ∑ k ∈ range (a.active i j), (1 + 3 * a.W i k)

/-- True denotes the P budget. Nonwaiting edges each pay 1+3W, with
a credit of 3 on departure from P or on return from Q respectively. -/
def bonus (b : Bool) (i j : ℕ) : ℕ :=
  if (if b then a.waits i < j else a.len i ≤ j) then 3 else 0

def budget (b : Bool) (i j : ℕ) : ℤ :=
  (if b then 2 * (a.pDone i j : ℤ) - a.qDone i j
   else 2 * (a.qDone i j : ℤ) - a.pDone i j) - a.charge i j + a.bonus b i j

def position (i j : ℕ) : ℤ :=
  (run ⟨0, 1 - (i : ℤ)⟩ ((a.pulse i).take j)).Z

lemma active_le (i j : ℕ) (hj : j ≤ a.len i) :
    a.active i j ≤ nonwaiting (a.n i) := by
  rw [len_eq] at hj
  have : 1 ≤ nonwaiting (a.n i) := by unfold nonwaiting; omega
  unfold active pDone qDone
  omega

lemma full_waits (i : ℕ) :
    a.pDone i (a.len i) = a.waits i ∧ a.qDone i (a.len i) = a.waits i := by
  unfold pDone qDone
  rw [len_eq]
  omega

variable {a}

lemma Valid.charge_bound (h : a.Valid) {i j : ℕ} (hi : 1 ≤ i) (hj : j ≤ a.len i) :
    a.charge i j ≤ a.K * i^6 := by
  have hm := a.active_le i j hj
  obtain ⟨hn, _, hc⟩ := h.capacity hi
  calc
    _ ≤ ∑ _k ∈ range (a.active i j), (1 + 3 * ((9 + a.r) * a.n i ^ 2)) := by
      apply Finset.sum_le_sum
      intro k hk
      have := h.weight i hi k (lt_of_lt_of_le (mem_range.mp hk) hm)
      omega
    _ = a.active i j * (1 + 3 * ((9 + a.r) * a.n i ^ 2)) := by simp
    _ ≤ nonwaiting (a.n i) * (1 + 3 * ((9 + a.r) * a.n i ^ 2)) := Nat.mul_le_mul_right _ hm
    _ ≤ _ := cost_bound hn hc

lemma Valid.budget_net (h : a.Valid) (b : Bool) (i : ℕ) (hi : 1 ≤ i) :
    (a.K : ℤ) * i ^ 6 ≤ a.budget b i (a.len i) := by
  have hcost : (a.charge i (a.len i) : ℤ) ≤ a.K * (i : ℤ)^6 := by
    exact_mod_cast h.charge_bound hi le_rfl
  unfold budget
  rw [(a.full_waits i).1, (a.full_waits i).2]
  simp only [ite_self, waits, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  linarith only [hcost, Nat.cast_nonneg (α := ℤ) (a.bonus b i (a.len i))]

lemma Valid.budget_loss (h : a.Valid) (b : Bool) (i : ℕ) (hi : 1 ≤ i)
    (j : ℕ) (hj : j ≤ a.len i) :
    -(3 * (a.K : ℤ) * i ^ 6) ≤ a.budget b i j := by
  have hcost : (a.charge i j : ℤ) ≤ a.K * (i : ℤ)^6 := by
    exact_mod_cast h.charge_bound hi hj
  have hp : (a.pDone i j : ℤ) ≤ 2 * a.K * (i : ℤ)^6 := by
    exact_mod_cast (show a.pDone i j ≤ a.waits i from min_le_right _ _)
  have hq : (a.qDone i j : ℤ) ≤ 2 * a.K * (i : ℤ)^6 := by
    exact_mod_cast (show a.qDone i j ≤ a.waits i from min_le_right _ _)
  unfold budget
  split <;> linarith only [hp, hq, hcost, Nat.cast_nonneg (α := ℤ) (a.bonus b i j),
    Nat.cast_nonneg (α := ℤ) (a.pDone i j), Nat.cast_nonneg (α := ℤ) (a.qDone i j)]

lemma Valid.position_net (h : a.Valid) (i : ℕ) (hi : 1 ≤ i) :
    36 * (i : ℤ)^8 - 5 * a.K * (i : ℤ)^7 ≤ a.position i (a.len i) := by
  have harea := (round_area ⟨0, 1 - (i : ℤ)⟩ (a.pre i)
    (duration (a.n i)) (a.post i)).2
  change (run _ (a.pulse i)).Z - 0 =
    (1 - (i : ℤ)) * (a.len i : ℤ) + (duration (a.n i) : ℤ)^2 at harea
  unfold position
  rw [show a.len i = (a.pulse i).length from rfl, List.take_length]
  have htime : (a.len i : ℤ) ≤ 5 * a.K * (i : ℤ)^6 := by exact_mod_cast h.len_bound hi
  have hn := h.capacity hi
  have ht : 6 * (i : ℤ)^4 ≤ (duration (a.n i) : ℤ) := by
    exact_mod_cast (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hn.2.1 4)).trans
      (duration_bounds hn.1).1
  have ht' := pow_le_pow_left₀ (by positivity) ht 2
  linarith only [harea, ht', Nat.cast_nonneg (α := ℤ) (a.len i),
    mul_le_mul_of_nonneg_left htime (Nat.cast_nonneg (α := ℤ) i)]

lemma Valid.position_loss (h : a.Valid) (i : ℕ) (hi : 1 ≤ i)
    (j : ℕ) (hj : j ≤ a.len i) :
    -(5 * (a.K : ℤ) * i^7) ≤ a.position i j := by
  have hp := prefix_loss ⟨0, 1 - (i : ℤ)⟩ (a.pre i) (duration (a.n i)) (a.post i) j hj
  change 0 - a.position i j ≤ ((1 - (i : ℤ)).natAbs : ℤ) * a.len i at hp
  have hb : ((1 - (i : ℤ)).natAbs : ℤ) ≤ (i : ℤ) := by omega
  have htime : (a.len i : ℤ) ≤ 5 * a.K * (i : ℤ)^6 := by exact_mod_cast h.len_bound hi
  have ht := mul_le_mul hb htime (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  linarith only [hp, ht]

/-- For a schedule satisfying the clearing and weight bounds, the
prescribed waits and pulse words keep all three coordinates nonnegative
with the following fixed initial values. -/
theorem Valid.safe (h : a.Valid) :
    (∀ b, Safe (budgetReserve a.K) a.len (a.budget b)) ∧
      Safe (positionReserve a.K) a.len a.position :=
  ⟨fun b => budget_safe (h.budget_net b) (h.budget_loss b),
    position_safe h.position_net h.position_loss⟩

end Schedule
end SLC.Reserves
