import Std

/-!
# Two loading stages for conditional termination

The control assumption is made explicit by `Pattern`. An infinite
control word can stay in either loading stage, or perform two idle
exits and continue with a machine computation. The predicate `sim p e`
represents that continuation. Connecting these words to a specific
universal machine and a fixed matrix is a separate step.

The readers use natural numbers for the two nonnegative integer
coordinates. Both read the current edge, and the positivity guard
tests the source of that edge.
-/

namespace SLC.PointRay

def tau (j : Nat) : Nat := 8 + 2*j^2 + 7*j

def A (p : Nat) : Nat := 2 ^ tau p

def B (p e : Nat) : Nat := 2 ^ tau (p+1+e)

/-- Start time with eight preparation edges and two growing slots per operation. -/
def elapsed : Nat → Nat
  | 0 => 8
  | j+1 => elapsed j + (4+2*j) + (5+2*j)

theorem elapsed_eq (j : Nat) : elapsed j = tau j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [elapsed, ih]
    unfold tau
    grind

theorem tau_strict {i j : Nat} (h : i < j) : tau i < tau j := by
  have h₂ := Nat.pow_le_pow_left (Nat.le_of_lt h) 2
  unfold tau
  omega

theorem exits_ordered (p e : Nat) : tau p < tau (p+1+e) := tau_strict (by omega)

theorem A_strict {p q : Nat} (h : p < q) : A p < A q :=
  Nat.pow_lt_pow_right (by decide : 1 < 2) (tau_strict h)

theorem B_strict (p : Nat) {e f : Nat} (h : e < f) : B p e < B p f :=
  A_strict (by omega : p+1+e < p+1+f)

theorem A_injective {p q : Nat} (h : A p = A q) : p = q := by
  rcases Nat.lt_trichotomy p q with lt|eq|gt
  · exact False.elim (Nat.ne_of_lt (A_strict lt) h)
  · exact eq
  · exact False.elim (Nat.ne_of_lt (A_strict gt) h.symm)

theorem B_injective (p : Nat) {e f : Nat} (h : B p e = B p f) : e = f := by
  have eq := A_injective (p := p+1+e) (q := p+1+f) h
  omega

/-! ## Infinite binary readers -/

def mark (k t : Nat) : Nat := if t = k then 1 else 0

def digits (k t : Nat) : Nat := if t ≤ k then 2^(k-t) else 0

/-- The bound on the bit is satisfied by each label of the graph. -/
structure Reads (u : Nat) (bit x : Nat → Nat) : Prop where
  start : x 0 = u
  label : ∀ t, bit t ≤ 1
  edge : ∀ t, x t = 2*x (t+1) + bit t

variable {u v : Nat} {bit x y : Nat → Nat}

theorem Reads.quotient (h : Reads u bit x) (t : Nat) : x t = u / 2^t := by
  induction t with
  | zero => simp [h.start]
  | succ t ih =>
    have h₁ := h.edge t
    have h₂ := h.label t
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← ih]
    omega

theorem Reads.vanish (h : Reads u bit x) {t : Nat} (ht : u ≤ t) : x t = 0 := by
  rw [h.quotient]
  exact Nat.div_eq_of_lt (Nat.lt_of_le_of_lt ht Nat.lt_two_pow_self)

/-- Two infinite readers of the same word agree, even when their
initial values were not assumed equal. -/
theorem Reads.unique (h : Reads u bit x) (g : Reads v bit y) : x = y := by
  have back (t k : Nat) (eq : x (t+k) = y (t+k)) : x t = y t := by
    induction k generalizing t with
    | zero => exact eq
    | succ k ih =>
      rw [h.edge t, g.edge t, ih (t+1) (by rwa [show t+1+k = t+k.succ by omega])]
  funext t
  apply back t (u+v)
  rw [h.vanish (by omega), g.vanish (by omega)]

theorem read_digits (k : Nat) : Reads (2^k) (mark k) (digits k) := by
  refine ⟨by simp [digits], ?_, ?_⟩
  · intro t
    unfold mark
    split <;> decide
  · intro t
    rcases Nat.lt_trichotomy t k with h|h|h
    · rw [digits, digits, mark, if_pos (by omega), if_pos (by omega), if_neg (by omega)]
      rw [show k-t = (k-(t+1)).succ by omega, Nat.pow_succ, Nat.mul_comm]
      omega
    · subst t
      simp [digits, mark, show ¬k+1 ≤ k by omega]
    · simp [digits, mark, show ¬t ≤ k by omega, show ¬t+1 ≤ k by omega, show t ≠ k by omega]

theorem read_mark_iff (u k : Nat) (x : Nat → Nat) :
    Reads u (mark k) x ↔ u = 2^k ∧ x = digits k := by
  constructor
  · intro h
    have he := h.unique (read_digits k)
    refine ⟨?_,he⟩
    rw [← h.start, he, (read_digits k).start]
  · rintro ⟨rfl,rfl⟩
    exact read_digits k

theorem positive_iff (k t : Nat) : 1 ≤ digits k t ↔ t ≤ k := by
  by_cases h : t ≤ k
  · rw [digits, if_pos h]
    exact ⟨fun _ => h,fun _ => Nat.pow_pos (by decide)⟩
  · simp [digits,h]

/-! ## Control words with and without exits -/

inductive Pattern where
  | inFirst
  | inSecond (p : Nat)
  | both (p e : Nat)

/-- The initial p increments consume p operations. An idle exit consumes
one more operation before the e increments in the second stage. -/
def Pattern.first : Pattern → Nat → Nat
  | .inFirst => fun _ => 0
  | .inSecond p | .both p _ => mark (elapsed p)

def Pattern.second : Pattern → Nat → Nat
  | .inFirst | .inSecond _ => fun _ => 0
  | .both p e => mark (elapsed (p+1+e))

/-- The source of the second marked edge is included. -/
def Pattern.test : Pattern → Nat → Prop
  | .inFirst | .inSecond _ => fun _ => True
  | .both p e => fun t => t ≤ elapsed (p+1+e)

def Allowed (sim : Nat → Nat → Prop) : Pattern → Prop
  | .inFirst | .inSecond _ => True
  | .both p e => sim p e

def Guard (w : Pattern) (y : Nat → Nat) : Prop :=
  ∀ t, w.test t → 1 ≤ y t

def Runs (sim : Nat → Nat → Prop) (u v : Nat) : Prop :=
  ∃ w x y, Allowed sim w ∧ Reads u w.first x ∧ Reads v w.second y ∧ Guard w y

/-- The second register alone forces both exits, even before using its bits. -/
theorem exits_forced (w : Pattern) (g : Reads v w.second y) (guard : Guard w y) :
    ∃ p e, w = .both p e := by
  have gone := g.vanish (Nat.le_refl v)
  cases w with
  | inFirst | inSecond _ =>
    have h := guard v trivial
    omega
  | both p e => exact ⟨p,e,rfl⟩

/-- Both readers are determined at every edge, including all later
machine instructions. Positivity holds exactly through the tested source. -/
theorem readers_iff (p e u v : Nat) (x y : Nat → Nat) :
    let w := Pattern.both p e
    (Reads u w.first x ∧ Reads v w.second y ∧ Guard w y) ↔
    u = A p ∧ v = B p e ∧ x = digits (tau p) ∧ y = digits (tau (p+1+e)) := by
  simp only [Pattern.first, Pattern.second, elapsed_eq, read_mark_iff, A, B]
  constructor
  · rintro ⟨⟨ha,hx⟩,⟨hb,hy⟩,_⟩
    exact ⟨ha,hb,hx,hy⟩
  · rintro ⟨ha,hb,rfl,rfl⟩
    refine ⟨⟨ha,rfl⟩,⟨hb,rfl⟩,fun t ht => (positive_iff _ _).mpr ?_⟩
    simpa only [Pattern.test,elapsed_eq] using ht

theorem point_ray (sim : Nat → Nat → Prop) (u v : Nat) :
    Runs sim u v ↔ ∃ p e, u = A p ∧ v = B p e ∧ sim p e := by
  constructor
  · rintro ⟨w,x,y,ok,h,g,guard⟩
    obtain ⟨p,e,rfl⟩ := exits_forced w g guard
    obtain ⟨hu,hv,_⟩ := (readers_iff p e u v x y).mp ⟨h,g,guard⟩
    exact ⟨p,e,hu,hv,ok⟩
  · rintro ⟨p,e,rfl,rfl,ok⟩
    exact ⟨.both p e,_,_,ok,(readers_iff _ _ _ _ _ _).mpr ⟨rfl,rfl,rfl,rfl⟩⟩

theorem point (sim : Nat → Nat → Prop) (p e : Nat) :
    Runs sim (A p) (B p e) ↔ sim p e := by
  rw [point_ray]
  constructor
  · rintro ⟨q,f,hq,hf,h⟩
    obtain rfl := A_injective hq
    obtain rfl := B_injective p hf
    exact h
  · exact fun h => ⟨p,e,rfl,rfl,h⟩

theorem ray (sim : Nat → Nat → Prop) (p : Nat) :
    (∀ v, ¬ Runs sim (A p) v) ↔ ∀ e, ¬ sim p e := by
  constructor
  · exact fun h e hs => h _ ((point sim p e).mpr hs)
  · intro h v run
    obtain ⟨q,e,hq,_,hs⟩ := (point_ray _ _ _).mp run
    obtain rfl := A_injective hq
    exact h e hs

theorem reject (sim : Nat → Nat → Prop) (u v : Nat)
    (bad : ∀ p e, u = A p → v ≠ B p e) : ¬ Runs sim u v := by
  intro run
  obtain ⟨p,e,hu,hv,_⟩ := (point_ray _ _ _).mp run
  exact bad p e hu hv

/-! ## Boundary checks -/

/-- Nonzero powers alone are insufficient. A marker at the first exit
time cannot also serve as a second exit. -/
theorem colliding_bits (sim : Nat → Nat → Prop) (p : Nat) :
    ¬ Runs sim (A p) (A p) := by
  apply reject
  intro q e eq
  obtain rfl := A_injective eq
  exact Nat.ne_of_lt (A_strict (by omega : p < p+1+e))

theorem missing_coordinate (sim : Nat → Nat → Prop) (n : Nat) :
    ¬ Runs sim 0 n ∧ ¬ Runs sim n 0 := by
  constructor
  · apply reject
    intro p e h
    have pos : 0 < A p := Nat.pow_pos (by decide)
    omega
  · apply reject
    intro p e _ h
    have pos : 0 < B p e := Nat.pow_pos (by decide)
    omega

/-- Omitting positivity admits an infinite run of the first stage at
(0,0), even if no simulation at all is permitted. -/
theorem missing_guard (sim : Nat → Nat → Prop) :
    (∃ w x y, Allowed sim w ∧ Reads 0 w.first x ∧ Reads 0 w.second y) ∧
    ¬ Runs sim 0 0 := by
  have r : Reads 0 (fun _ => 0) (fun _ => 0) :=
    ⟨rfl,fun _ => by decide,fun _ => rfl⟩
  exact ⟨⟨.inFirst,_,_,trivial,r,r⟩,(missing_coordinate sim 0).1⟩

/-- Extending the guard to the target of the second exit excludes
every completed load. -/
theorem final_edge (p e : Nat) (h : Reads v (Pattern.both p e).second y) :
    y (tau (p+1+e)) = 1 ∧ y (tau (p+1+e)+1) = 0 := by
  simp only [Pattern.second, elapsed_eq, read_mark_iff] at h
  rw [h.2]
  simp [digits,show ¬ tau (p+1+e)+1 ≤ tau (p+1+e) by omega]

theorem target_guard_impossible (w : Pattern) (h : Reads v w.second y) :
    ¬ (∀ t, w.test t → 1 ≤ y (t+1)) := by
  intro bad
  cases w with
  | inFirst | inSecond _ =>
    have gone := h.vanish (by omega : v ≤ v+1)
    have pos := bad v trivial
    omega
  | both p e =>
    have pos := bad (elapsed (p+1+e)) (Nat.le_refl _)
    rw [elapsed_eq, (final_edge p e h).2] at pos
    omega

end SLC.PointRay
