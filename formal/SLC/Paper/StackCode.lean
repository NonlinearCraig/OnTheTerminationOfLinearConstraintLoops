import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Stack codes, padded prefixes and branch selection (Lemma 46)

The top of a stack is its first digit. Zero is the padding symbol.
The bounds also hold for stacks containing explicit zero digits.
-/
namespace SLC.StackCode

open Finset

abbrev Digit (m : ℕ) := Fin (m+1)
abbrev Stack (m : ℕ) := List (Digit m)

variable {m B : ℕ}

def top : Stack m → Digit m
  | [] => 0
  | d::_ => d

def push (B : ℕ) (d : Digit m) (x : ℚ) := (d.val + x) / B

def pop (B : ℕ) (d : Digit m) (x : ℚ) := (B : ℚ) * x - d.val

def code (B : ℕ) : Stack m → ℚ
  | [] => 0
  | d::s => push B d (code B s)

def theta (m B : ℕ) : ℚ := m / ((B : ℚ) - 1)

private theorem base_pos (hb : m + 1 < B) : (0 : ℚ) < B := by
  exact_mod_cast (show 0 < B by omega)

theorem theta_lt (hb : m + 1 < B) : theta m B < 1 := by
  have gt : (m : ℚ) + 1 < B := by exact_mod_cast hb
  have hp : 0 < (B : ℚ) - 1 := by linarith [Nat.cast_nonneg (α := ℚ) m]
  exact (div_lt_iff₀ hp).mpr (by linarith)

theorem code_bounds (hb : m + 1 < B) (s : Stack m) :
    0 ≤ code B s ∧ code B s ≤ theta m B := by
  have gt : (m : ℚ) + 1 < B := by exact_mod_cast hb
  have hp : 0 < (B : ℚ) - 1 := by linarith [Nat.cast_nonneg (α := ℚ) m]
  have e : theta m B * ((B : ℚ) - 1) = m := div_mul_cancel₀ _ hp.ne'
  induction s with
  | nil => exact ⟨le_rfl,div_nonneg (Nat.cast_nonneg _) hp.le⟩
  | cons d s ih =>
    refine ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) ih.1) (base_pos hb).le,
      (div_le_iff₀ (base_pos hb)).mpr ?_⟩
    have le : (d.val : ℚ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ d.isLt
    linarith only [e,le,ih.2]

/-- Popping the empty stack leaves code zero. -/
theorem pop_code (hb : m + 1 < B) (s : Stack m) :
    pop B (top s) (code B s) = code B s.tail := by
  cases s with
  | nil => simp [pop,top,code]
  | cons d s =>
    simp only [pop,top,code,push,List.tail_cons,mul_div_cancel₀ _ (base_pos hb).ne']
    ring

def word (B : ℕ) : ℕ → Stack m → ℕ
  | 0,_ => 0
  | j+1,s => (top s).val * B^j + word B j s.tail

def Agrees : ℕ → Stack m → Stack m → Prop
  | 0,_,_ => True
  | j+1,s,t => top s = top t ∧ Agrees j s.tail t.tail

theorem word_lt (hb : m + 1 < B) (j : ℕ) (s : Stack m) : word B j s < B^j := by
  induction j generalizing s with
  | zero => simp [word]
  | succ j ih =>
    rw [word,pow_succ']
    calc
      _ < (top s).val * B^j + B^j := Nat.add_lt_add_left (ih _) _
      _ = ((top s).val + 1) * B^j := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ((top s).isLt.trans hb)

private theorem word_less (hb : m + 1 < B) (j : ℕ) {s t : Stack m} (h : top s < top t) :
    word B (j+1) s < word B (j+1) t := by
  rw [word,word]
  calc
    _ < (top s).val * B^j + B^j := Nat.add_lt_add_left (word_lt hb j _) _
    _ = ((top s).val + 1) * B^j := by ring
    _ ≤ (top t).val * B^j := Nat.mul_le_mul_right _ h
    _ ≤ _ := Nat.le_add_right _ _

theorem word_eq (hb : m + 1 < B) (j : ℕ) (s t : Stack m) :
    word B j s = word B j t ↔ Agrees j s t := by
  induction j generalizing s t with
  | zero => simp [word,Agrees]
  | succ j ih =>
    rcases lt_trichotomy (top s) (top t) with h|h|h
    · exact iff_of_false (word_less hb j h).ne (fun p => h.ne p.1)
    · simp [word,Agrees,h,ih]
    · exact iff_of_false (word_less hb j h).ne' (fun p => h.ne' p.1)

/-- This identity also accounts for every padded zero after exhaustion. -/
theorem residual (hb : m + 1 < B) (j : ℕ) (s : Stack m) :
    (B : ℚ)^j * code B s - word B j s = code B (s.drop j) := by
  induction j generalizing s with
  | zero => simp [word]
  | succ j ih =>
    have p := pop_code hb s
    unfold pop at p
    have tail : s.drop (j+1) = s.tail.drop j := by cases s <;> simp
    rw [tail,← ih s.tail,← p,word,pow_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
    ring

def indicator (θ u : ℚ) : ℚ :=
  max 0 (min 1 (min (1 + u/(1-θ)) ((1-u)/(1-θ))))

private theorem one {θ u : ℚ} (ht : θ < 1) (lo : 0 ≤ u) (hi : u ≤ θ) :
    indicator θ u = 1 := by
  have z : 0 < 1-θ := by linarith
  have l : 1 ≤ 1 + u/(1-θ) := le_add_of_nonneg_right (div_nonneg lo z.le)
  have r : 1 ≤ (1-u)/(1-θ) := (le_div_iff₀ z).mpr (by linarith)
  rw [indicator,min_eq_left (le_min l r),max_eq_right zero_le_one]

private theorem left {θ u : ℚ} (ht : θ < 1) (lo : u ≤ θ-1) :
    indicator θ u = 0 := by
  have v : u/(1-θ) ≤ -1 := (div_le_iff₀ (by linarith : 0 < 1-θ)).mpr (by linarith)
  exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))

private theorem right {θ u : ℚ} (ht : θ < 1) (hi : 1 ≤ u) :
    indicator θ u = 0 := by
  have v : (1-u)/(1-θ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans v))

def test (m B j a : ℕ) (x : ℚ) : ℚ :=
  indicator (theta m B) ((B : ℚ)^j * x - a)

theorem test_code (hb : m + 1 < B) (j a : ℕ) (s : Stack m) :
    test m B j a (code B s) = if word B j s = a then 1 else 0 := by
  have e := residual hb j s
  obtain ⟨lo,hi⟩ := code_bounds hb (s.drop j)
  unfold test
  rcases lt_trichotomy (word B j s) a with h|rfl|h
  · rw [if_neg h.ne]
    have z : (word B j s : ℚ) + 1 ≤ a := by exact_mod_cast h
    exact left (theta_lt hb) (by linarith only [hi,e,z])
  · rw [if_pos rfl,e]
    exact one (theta_lt hb) lo hi
  · rw [if_neg h.ne']
    have z : (a : ℚ) + 1 ≤ word B j s := by exact_mod_cast h
    exact right (theta_lt hb) (by linarith only [lo,e,z])

theorem padded_prefix (hb : m + 1 < B) (j : ℕ) (s t : Stack m) :
    test m B j (word B j t) (code B s) = 1 ↔ Agrees j s t := by
  rw [test_code hb,← word_eq hb]
  simp

def low (m B k : ℕ) : ℚ := ((k : ℚ)-1+theta m B) / B
def high (B k : ℕ) : ℚ := (k : ℚ) / B

def tau (m B k : ℕ) : ℚ := (low m B k + high B k)/2
def margin (m B k : ℕ) : ℚ := (high B k - low m B k)/2

theorem separation (hb : m + 1 < B) (k : ℕ) :
    0 < margin m B k ∧ low m B k < tau m B k ∧ tau m B k < high B k := by
  have lt : low m B k < high B k :=
    (div_lt_div_iff_of_pos_right (base_pos hb)).mpr (by linarith [theta_lt hb])
  unfold margin tau
  constructor
  · linarith
  constructor <;> linarith

theorem probability (hb : m + 1 < B) {k : ℕ} (hk : 1 ≤ k) (km : k ≤ m) :
    0 < tau m B k ∧ tau m B k < 1 := by
  obtain ⟨_,l,h⟩ := separation hb k
  have kq : (1 : ℚ) ≤ k := by exact_mod_cast hk
  have z : 0 ≤ theta m B := (code_bounds hb []).2
  exact ⟨lt_of_le_of_lt (div_nonneg (by linarith) (base_pos hb).le) l,
    h.trans ((div_lt_iff₀ (base_pos hb)).mpr (by
      rw [one_mul]; exact_mod_cast (show k < B by omega)))⟩

/-- The gap is uniform over all stack lengths, including the empty stack. -/
theorem threshold (hb : m + 1 < B) (k : ℕ) (s : Stack m) :
    (k ≤ (top s).val → margin m B k ≤ code B s - tau m B k) ∧
    ((top s).val < k → code B s - tau m B k ≤ -margin m B k) := by
  have eq := pop_code hb s
  unfold pop at eq
  obtain ⟨l,h⟩ := code_bounds hb s.tail
  unfold margin tau
  constructor
  · intro hk
    have le : (k : ℚ) ≤ (top s).val := by exact_mod_cast hk
    have hi : high B k ≤ code B s := (div_le_iff₀ (base_pos hb)).mpr (by
      linarith only [eq,l,le])
    linarith only [hi]
  · intro hk
    have le : ((top s).val : ℚ) + 1 ≤ k := by exact_mod_cast hk
    have lo : code B s ≤ low m B k := (le_div_iff₀ (base_pos hb)).mpr (by
      linarith only [eq,h,le])
    linarith only [lo]

theorem accept_iff (hb : m + 1 < B) (k : ℕ) (s : Stack m) :
    tau m B k < code B s ↔ k ≤ (top s).val := by
  obtain ⟨pos,_⟩ := separation hb k
  obtain ⟨yes,no⟩ := threshold hb k s
  constructor
  · intro h
    by_contra! bad
    linarith only [no bad,h,pos]
  · intro h
    linarith only [yes h,pos]

def clip (x : ℚ) := max 0 (min 1 x)

theorem clip_id {x : ℚ} (z : 0 ≤ x) (u : x ≤ 1) : clip x = x := by
  rw [clip,min_eq_right u,max_eq_right z]

/-- One scalar output coordinate, allowing a different expression per branch. -/
def select (m B j k : ℕ) (f : Fin (B^j) → Fin (B^k) → ℚ → ℚ → ℚ) (x y : ℚ) : ℚ :=
  ∑ a, ∑ b, min (test m B j a.val x) (min (test m B k b.val y) (clip (f a b x y)))

def index (hb : m + 1 < B) (j : ℕ) (s : Stack m) : Fin (B^j) :=
  ⟨word B j s,word_lt hb j s⟩

private theorem test_index (hb : m + 1 < B) (j : ℕ) (s : Stack m) (a : Fin (B^j)) :
    test m B j a.val (code B s) = if index hb j s = a then 1 else 0 := by
  simp [test_code hb,Fin.ext_iff,index]

theorem select_code (hb : m + 1 < B) (j k : ℕ)
    (f : Fin (B^j) → Fin (B^k) → ℚ → ℚ → ℚ) (s t : Stack m) :
    select m B j k f (code B s) (code B t) =
      clip (f (index hb j s) (index hb k t) (code B s) (code B t)) := by
  unfold select
  have cl (x) : 0 ≤ clip x := le_max_left _ _
  have cu (x) : clip x ≤ 1 := max_le zero_le_one (min_le_left _ _)
  rw [sum_eq_single (index hb j s)]
  · rw [sum_eq_single (index hb k t)]
    · simp only [test_index hb,if_true,min_eq_right (cu _)]
    · intro b _ ne
      simp only [test_index hb,if_true,if_neg ne.symm,min_eq_left (cl _),
        min_eq_right zero_le_one]
    · simp
  · intro a _ ne
    apply sum_eq_zero
    intro b _
    rw [test_index hb,if_neg ne.symm,test_index hb]
    apply min_eq_left
    split <;> exact le_min (by norm_num) (cl _)
  · simp

/-- Each branch has already chosen the new mark from the old control
and the adjacent symbol, taking a padded zero to mean a blank. -/
inductive Move (m : ℕ) where
  | left (written mark : Digit m)
  | right (written mark : Digit m)
  | stay (mark : Digit m)

def move (s t : Stack m) : Move m → Stack m × Stack m
  | .left w d => (s.tail, d::w::t.tail)
  | .right w d => (w::s, d::t.tail.tail)
  | .stay d => (s, d::t.tail)

abbrev Table (m B : ℕ) := Fin (B^1) → Fin (B^2) → Move m

def next (hb : m + 1 < B) (T : Table m B) (s t : Stack m) :=
  move s t (T (index hb 1 s) (index hb 2 t))

def affine (B a b : ℕ) (x y : ℚ) : Move m → ℚ × ℚ
  | .left w d => ((B : ℚ)*x-a, push B d (push B w ((B : ℚ)*y-(b/B : ℕ))))
  | .right w d => (push B w x, push B d ((B : ℚ)^2*y-b))
  | .stay d => (x,push B d ((B : ℚ)*y-(b/B : ℕ)))

private theorem first_digit (hb : m+1 < B) (s : Stack m) :
    word B 2 s / B = (top s).val := by
  have eq : word B 2 s = word B 1 s.tail + B * (top s).val := by
    rw [word,pow_one,mul_comm,add_comm]
  have l : word B 1 s.tail < B := by simpa only [pow_one] using word_lt hb 1 s.tail
  rw [eq,Nat.add_mul_div_left _ _ (show 0 < B by omega),Nat.div_eq_of_lt l,zero_add]

theorem affine_code (hb : m+1 < B) (s t : Stack m) (d : Move m) :
    affine B (word B 1 s) (word B 2 t) (code B s) (code B t) d =
      (code B (move s t d).1,code B (move s t d).2) := by
  have e : t.drop 2 = t.tail.tail := by
    cases t with
    | nil => rfl
    | cons _ t => cases t <;> rfl
  have h := pop_code hb t
  unfold pop at h
  have hs := residual hb 1 s
  rw [pow_one,List.drop_one] at hs
  cases d <;> simp only [affine,move,code,first_digit hb,h,residual hb,e,hs]

def step (m B : ℕ) (T : Table m B) (x y : ℚ) : ℚ × ℚ :=
  (select m B 1 2 (fun a b u v => (affine B a.val b.val u v (T a b)).1) x y,
   select m B 1 2 (fun a b u v => (affine B a.val b.val u v (T a b)).2) x y)

theorem step_code (hb : m+1 < B) (T : Table m B) (s t : Stack m) :
    step m B T (code B s) (code B t) =
      (code B (next hb T s t).1,code B (next hb T s t).2) := by
  have eq (u : Stack m) : clip (code B u) = code B u :=
    clip_id (code_bounds hb u).1 ((code_bounds hb u).2.trans (theta_lt hb).le)
  rw [step,select_code hb,select_code hb]
  change (clip (affine B (word B 1 s) (word B 2 t) (code B s) (code B t)
    (T (index hb 1 s) (index hb 2 t))).1,
    clip (affine B (word B 1 s) (word B 2 t) (code B s) (code B t)
    (T (index hb 1 s) (index hb 2 t))).2) = _
  rw [affine_code hb,eq,eq]
  rfl

/-- Simulation of any number of steps of the same finite table. -/
theorem iterate_code (hb : m+1 < B) (T : Table m B) (s : Stack m × Stack m) (j : ℕ) :
    (fun p => step m B T p.1 p.2)^[j] (code B s.1,code B s.2) =
      let v := (fun p => next hb T p.1 p.2)^[j] s
      (code B v.1,code B v.2) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih]
    simp only [Function.iterate_succ_apply',step_code hb]

end SLC.StackCode
