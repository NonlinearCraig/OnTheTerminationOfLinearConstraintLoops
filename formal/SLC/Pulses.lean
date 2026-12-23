import Std

/-!
# Equal-length calls and pulse area

Section 3 of *On the Termination of Linear Constraint Loops*.
First count operations at the level of truthful counter tests. Then
count individual edges and read the **old** velocity on each edge.
The word for a round includes both runs, all non-pulse steps and
the return edge. The guard is treated separately from the updates.
-/

namespace SLC.Pulses

/-! ## Completed calls at constant capacity -/

/-- The scratch counter is at i. An iteration increments it and executes
one inner call. The exit must test that the complement is zero. -/
inductive Up (inner : Nat → Prop) (n : Nat) : Nat → Nat → Prop
  | exit : Up inner n n 1
  | more {i u t : Nat} :
      i < n → inner u → Up inner n (i+1) t → Up inner n i (1+u+t)

/-- Each decrement costs one operation. So does the final zero test. -/
inductive Down : Nat → Nat → Prop
  | exit : Down 0 1
  | more {i t : Nat} : Down i t → Down (i+1) (1+t)

/-- Possible operation counts for a completed call from a fresh scratch
counter. The inner call uses separate registers. -/
def Call (n : Nat) : Nat → Nat → Prop
  | 0, t => t = 1
  | k+1, t => ∃ u d, Up (Call n k) n 0 u ∧ Down n d ∧ t = u+d

def calls (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => n * calls n k + 2*n + 2

theorem up_spec {inner : Nat → Prop} {L : Nat} (subcall : ∀ k, inner k ↔ k = L)
    (n i u : Nat) :
    Up inner n i u ↔ i ≤ n ∧ u = (n-i) * (1+L) + 1 := by
  constructor
  · intro h
    induction h with
    | exit => simp
    | @more i u t hi hu _ ih =>
      have hL := (subcall _).mp hu
      rw [show n-i = (n-(i+1)).succ by omega, Nat.succ_mul]
      omega
  · rintro ⟨hi, rfl⟩
    generalize eq : n-i = r
    induction r generalizing i with
    | zero =>
      have h : i = n := by omega
      subst i
      simpa using (Up.exit (inner := inner) (n := n))
    | succ r ih =>
      have next := ih (i+1) (by omega) (by omega)
      rw [Nat.succ_mul, show r*(1+L)+(1+L)+1 = 1+L+(r*(1+L)+1) by omega]
      exact .more (by omega) ((subcall _).mpr rfl) next

theorem down_spec (n t : Nat) : Down n t ↔ t = n+1 := by
  constructor
  · intro h
    induction h <;> omega
  · rintro rfl
    induction n with
    | zero => exact .exit
    | succ n ih =>
      rw [show n.succ+1 = 1+(n+1) by omega]
      exact .more ih

theorem call_spec (n k t : Nat) : Call n k t ↔ t = calls n k := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    simp only [Call, up_spec ih, Nat.zero_le, Nat.sub_zero, true_and, down_spec, calls]
    constructor
    · rintro ⟨u,d, rfl, rfl, rfl⟩
      grind
    · intro h
      exact ⟨_, _, rfl, rfl, by grind⟩

/-- One operation has two n-edge slots at constant capacity. -/
def duration (n : Nat) : Nat := 2*n*calls n 3

theorem duration_eq (n : Nat) : duration n = 2*n*(3*n^3 + 4*n^2 + 4*n + 2) := by
  simp only [duration, calls]
  grind

theorem equal_duration {n t₁ t₂ : Nat} (h₁ : Call n 3 t₁) (h₂ : Call n 3 t₂) :
    2*n*t₁ = duration n ∧ 2*n*t₂ = duration n := by
  rw [(call_spec _ _ _).mp h₁, (call_spec _ _ _).mp h₂]
  exact ⟨rfl, rfl⟩

/-! ## Edge-by-edge dynamics -/

structure State where
  Z : Int
  b : Int
  deriving DecidableEq, Repr

def State.step (s : State) (a : Int) : State := ⟨s.Z+s.b, s.b+a⟩

def run (s : State) (w : List Int) : State := w.foldl State.step s

theorem run_append (s : State) (u v : List Int) :
    run s (u ++ v) = run (run s u) v := List.foldl_append

open List (replicate)

/-- The doubled area avoids division when summing an arithmetic progression. -/
theorem uniform (s : State) (a : Int) (k : Nat) :
    (run s (replicate k a)).b = s.b + (k : Int)*a ∧
    2*(run s (replicate k a)).Z =
      2*s.Z + 2*(k : Int)*s.b + (k : Int)*(k-1 : Int)*a := by
  induction k generalizing s with
  | zero => simp [run]
  | succ k ih =>
    rw [List.replicate_succ]
    change (run (s.step a) (replicate k a)).b = _ ∧
      2*(run (s.step a) (replicate k a)).Z = _
    rw [(ih _).1, (ih _).2]
    simp only [State.step]
    grind

theorem coast (s : State) (k : Nat) :
    (run s (replicate k 0)).b = s.b ∧
    (run s (replicate k 0)).Z = s.Z + (k : Int)*s.b := by
  have h := uniform s 0 k
  simp at h
  grind

def pair (T : Nat) : List Int := replicate T 1 ++ replicate T (-1)

theorem pair_area (s : State) (T : Nat) :
    (run s (pair T)).b = s.b ∧
    (run s (pair T)).Z = s.Z + 2*(T : Int)*s.b + (T : Int)^2 := by
  rw [pair, run_append]
  have h₁ := uniform s 1 T
  have h₂ := uniform (run s (replicate T 1)) (-1) T
  rw [h₁.1] at h₂
  grind

/-- The two non-pulse intervals can be arbitrarily long, including waits. -/
def word (pre T post : Nat) : List Int :=
  replicate pre 0 ++ pair T ++ replicate post 0 ++ [-1]

theorem word_length (pre T post : Nat) :
    (word pre T post).length = pre + 2*T + post + 1 := by
  simp [word, pair]
  omega

theorem round_area (s : State) (pre T post : Nat) :
    (run s (word pre T post)).b = s.b - 1 ∧
    (run s (word pre T post)).Z - s.Z =
      s.b * ((word pre T post).length : Int) + (T : Int)^2 := by
  rw [word_length]
  simp only [word, run_append]
  have last (z : State) : run z [-1] = z.step (-1) := rfl
  simp only [last, State.step, (coast _ _).1, (coast _ _).2,
    (pair_area _ _).1, (pair_area _ _).2]
  grind

/-! ## Every prefix, including a partially completed pulse -/

/-- Velocity on each source state of the word. -/
def Speeds (lo hi : Int) (s : State) (w : List Int) : Prop :=
  ∀ t, t < w.length → lo ≤ (run s (w.take t)).b ∧ (run s (w.take t)).b ≤ hi

theorem Speeds.append {lo hi : Int} {s : State} {u v : List Int}
    (hu : Speeds lo hi s u) (hv : Speeds lo hi (run s u) v) :
    Speeds lo hi s (u ++ v) := by
  intro t ht
  by_cases h : t < u.length
  · rw [List.take_append_of_le_length (by omega : t ≤ u.length)]
    exact hu t h
  · rw [List.length_append] at ht
    rw [List.take_append, List.take_of_length_le (by omega : u.length ≤ t), run_append]
    exact hv _ (by omega)

theorem coast_speeds {lo hi : Int} (s : State) (k : Nat) (h : lo ≤ s.b ∧ s.b ≤ hi) :
    Speeds lo hi s (replicate k 0) := by
  intro t _
  rw [List.take_replicate, (coast _ _).1]
  exact h

theorem pair_speeds (s : State) (T : Nat) : Speeds s.b (s.b+T) s (pair T) := by
  apply Speeds.append
  · intro t _
    rw [List.take_replicate, (uniform _ _ _).1]
    simp only [Int.mul_one]
    omega
  · intro t _
    rw [List.take_replicate, (uniform _ _ _).1, (uniform _ _ _).1]
    simp only [Int.mul_neg, Int.mul_one]
    omega

theorem round_speeds (s : State) (pre T post : Nat) :
    Speeds s.b (s.b+T) s (word pre T post) := by
  apply Speeds.append
  · apply Speeds.append
    · apply Speeds.append
      · exact coast_speeds _ _ (by omega)
      · have h := pair_speeds (run s (replicate pre 0)) T
        rw [(coast s pre).1] at h
        exact h
    · apply coast_speeds
      rw [run_append, (pair_area _ _).1, (coast _ _).1]
      omega
  · intro t ht
    have h : t = 0 := by simpa using ht
    rw [h, List.take_zero]
    have hnil (z : State) : run z [] = z := rfl
    rw [hnil, run_append, (coast _ _).1, run_append, (pair_area _ _).1, (coast _ _).1]
    omega

theorem Speeds.displacement {lo hi : Int} {s : State} {w : List Int}
    (hw : Speeds lo hi s w) (t : Nat) (ht : t ≤ w.length) :
    (t : Int)*lo ≤ (run s (w.take t)).Z - s.Z ∧
    (run s (w.take t)).Z - s.Z ≤ (t : Int)*hi := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    have h := hw t (by omega)
    have h' := ih (by omega)
    rw [List.take_succ_eq_append_getElem (by omega : t < w.length), run_append]
    have one (z : State) (a : Int) : run z [a] = z.step a := rfl
    simp only [one, State.step, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

theorem prefix_loss (s : State) (pre T post t : Nat)
    (ht : t ≤ (word pre T post).length) :
    s.Z - (run s ((word pre T post).take t)).Z ≤
      (s.b.natAbs : Int) * (word pre T post).length := by
  have h := ((round_speeds s pre T post).displacement t ht).1
  have h₁ := Int.mul_le_mul_of_nonneg_right
    (Int.le_natAbs (a := -s.b)) (Int.natCast_nonneg t)
  have h₂ := Int.mul_le_mul_of_nonneg_left
    (by omega : (t : Int) ≤ (word pre T post).length) (Int.natCast_nonneg s.b.natAbs)
  rw [Int.natAbs_neg, Int.neg_mul, Int.mul_comm s.b] at h₁
  omega

/-! ## Infinitely many returns -/

def Rounds (s : Nat → State) (pre T post : Nat → Nat) : Prop :=
  ∀ i, s (i+1) = run (s i) (word (pre i) (T i) (post i))

theorem Rounds.velocity {s : Nat → State} {pre T post : Nat → Nat}
    (hr : Rounds s pre T post) (i : Nat) : (s i).b = (s 0).b - i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [hr i, (round_area _ _ _ _).1, ih]
    omega

theorem Rounds.no_repeat {s : Nat → State} {pre T post : Nat → Nat}
    (hr : Rounds s pre T post) {i j : Nat} (h : i < j) : s i ≠ s j := by
  intro he
  have h' := hr.velocity i
  rw [he, hr.velocity j] at h'
  omega

/-- Even if the guard is checked only at returns, the pulses must be
unbounded on every tail of an infinite sequence of rounds. -/
theorem Rounds.unbounded {s : Nat → State} {pre T post : Nat → Nat}
    (hr : Rounds s pre T post) (guard : ∀ i, 0 ≤ (s i).Z) (cut B : Nat) :
    ∃ i, cut ≤ i ∧ B < T i := by
  apply Classical.byContradiction
  intro bounded
  let start := cut + (s 0).b.natAbs + B + 1
  have drops (i : Nat) (hi : start ≤ i) : (s (i+1)).Z ≤ (s i).Z - 1 := by
    have hT : T i ≤ B := by
      apply Nat.le_of_not_gt
      intro h
      exact bounded ⟨i, by unfold start at hi; omega, h⟩
    let w := word (pre i) (T i) (post i)
    have speed : (s i).b + T i ≤ -1 := by
      rw [hr.velocity]
      unfold start at hi
      omega
    have loss := ((round_speeds (s i) (pre i) (T i) (post i)).displacement
        w.length (Nat.le_refl _)).2
    rw [List.take_length, ← hr i] at loss
    have neg := Int.mul_le_mul_of_nonneg_left speed (Int.natCast_nonneg w.length)
    rw [Int.mul_neg, Int.mul_one] at neg
    have pos : 0 < w.length := by unfold w; rw [word_length]; omega
    omega
  have bound (j : Nat) : (s (start+j)).Z ≤ (s start).Z - j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := drops (start+j) (by omega)
      rw [Nat.add_assoc start j 1] at h
      omega
  have h₁ := bound ((s start).Z.natAbs+1)
  have h₂ := guard (start + ((s start).Z.natAbs+1))
  omega

/-! ## Parameters and finite input choice -/

/-- On the ordinary separator, c-a = d. After j transfers from c to a,
c-a = d-2j. The sign on the first edge claiming zero is negative. -/
theorem load_program (p d j : Nat) (hj : j ≤ d) :
    ((d : Int) ≤ (p : Int)*1 ∧ (d : Int)-2*j ≤ (p : Int)*(-1)) ↔ d = p ∧ j = d := by
  simp only [Int.mul_one, Int.mul_neg]
  omega

theorem ordinary_transfer (p j : Nat) :
    (p : Int)-2*j ≤ (p : Int)*1 := by
  omega

def capacity (p e t s r : Nat) : Nat := 4 + 2 * (e+1+p+1+p+1+2*t+1+s+r+1)

theorem duration_mono {n m : Nat} (h : n ≤ m) : duration n ≤ duration m := by
  rw [duration_eq, duration_eq]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h)
    (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add
         (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 3))
         (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)))
         (Nat.mul_le_mul_left _ h)) (Nat.le_refl _))

private theorem finite_choice (e t : Nat → Nat) (B : Nat)
    (h : ∀ H, ∃ i, e i ≤ B ∧ H < t i) :
    ∃ input, input ≤ B ∧ ∀ H, ∃ i, e i = input ∧ H < t i := by
  induction B with
  | zero =>
    refine ⟨0, Nat.le_refl _, fun H => ?_⟩
    obtain ⟨i, hi, ht⟩ := h H
    exact ⟨i, by omega, ht⟩
  | succ B ih =>
    by_cases top : ∀ H, ∃ i, e i = B+1 ∧ H < t i
    · exact ⟨B+1, Nat.le_refl _, top⟩
    · obtain ⟨M, hm⟩ := Classical.not_forall.mp top
      have low (H : Nat) : ∃ i, e i ≤ B ∧ H < t i := by
        obtain ⟨i, hi, ht⟩ := h (M+H)
        have hne : e i ≠ B+1 := fun he => hm ⟨i, he, by omega⟩
        exact ⟨i, by omega, by omega⟩
      obtain ⟨x,hx,hx'⟩ := ih low
      exact ⟨x, by omega, hx'⟩

/-- The trial-to-input implication of Lemma 10 after extraction of
genuine rounds. The input may vary freely between rounds in [0,B]. -/
theorem Rounds.unbounded_input {s : Nat → State} {pre T post : Nat → Nat}
    (hr : Rounds s pre T post) (guard : ∀ i, 0 ≤ (s i).Z)
    (p r B : Nat) (e t total : Nat → Nat)
    (inputs : ∀ i, e i ≤ B)
    (registers : ∀ i, total i ≤ 2*e i+p+t i)
    (pulses : ∀ i, T i = duration (capacity p (e i) (t i) (total i) r)) :
    ∃ input, input ≤ B ∧ ∀ H, ∃ i, e i = input ∧ H < t i := by
  apply finite_choice
  intro H
  obtain ⟨i, _, hi⟩ := hr.unbounded guard 0 (duration (capacity p B H (2*B+p+H) r))
  refine ⟨i, inputs i, ?_⟩
  apply Nat.lt_of_not_ge
  intro h
  have he := inputs i
  have ht := registers i
  rw [pulses] at hi
  exact Nat.not_le_of_gt hi (duration_mono (by unfold capacity; omega))

/-- If the extracted trials are valid prefixes and shorter prefixes of
valid computations are valid, one input supports every finite length. -/
theorem Rounds.all_depths {s : Nat → State} {pre T post : Nat → Nat}
    (hr : Rounds s pre T post) (guard : ∀ i, 0 ≤ (s i).Z)
    (p r B : Nat) (e t total : Nat → Nat)
    (inputs : ∀ i, e i ≤ B)
    (registers : ∀ i, total i ≤ 2*e i+p+t i)
    (pulses : ∀ i, T i = duration (capacity p (e i) (t i) (total i) r))
    (valid : Nat → Nat → Prop) (trials : ∀ i, valid (e i) (t i))
    (truncate : ∀ x j k, j ≤ k → valid x k → valid x j) :
    ∃ input, input ≤ B ∧ ∀ j, valid input j := by
  obtain ⟨x, hx, unbounded⟩ :=
    hr.unbounded_input guard p r B e t total inputs registers pulses
  refine ⟨x, hx, fun j => ?_⟩
  obtain ⟨i, rfl, hl⟩ := unbounded j
  exact truncate _ _ _ (Nat.le_of_lt hl) (trials i)

end SLC.Pulses
