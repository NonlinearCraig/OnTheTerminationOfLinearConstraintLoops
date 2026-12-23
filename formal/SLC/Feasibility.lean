import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators

/-!
# An executable finite test for integer linear feasibility

This is a reference algorithm, intended for the computability argument.
It reads simultaneous signed binary expansions from the least significant
end. A state is the remaining vector of lower bounds. A final sign extension
has coordinates 0 or -1. There is a finite box closed under all digit moves.
-/

namespace SLC.Feasibility

open Finset

variable {D I : Type}

def digit (b : D → Bool) : D → ℤ := fun j => if b j then 1 else 0

variable (L : I → ((D → ℤ) →+ ℤ))

def Sat (h : I → ℤ) : Prop := ∃ x, ∀ i, h i ≤ L i x

/-- ceil((h - L b) / 2), with Euclidean division also for negative integers. -/
def next (h : I → ℤ) (b : D → Bool) : I → ℤ :=
  fun i => (h i - L i (digit b) + 1) / 2

theorem digit_step (h : I → ℤ) (b : D → Bool) (x : D → ℤ) :
    (∀ i, next L h b i ≤ L i x) ↔ ∀ i, h i ≤ L i (x + x + digit b) := by
  apply forall_congr'
  intro i
  rw [map_add, map_add]
  unfold next
  omega

variable [Fintype D] [DecidableEq D] [Fintype I]

/-- The fuel counts digit moves before the final sign extension. -/
def accepts : ℕ → (I → ℤ) → Bool
  | 0, h => decide (∃ b : D → Bool, ∀ i, h i ≤ L i (-digit b))
  | k+1, h => accepts k h || decide (∃ b : D → Bool, accepts k (next L h b) = true)

theorem accepts_succ (k : ℕ) (h : I → ℤ) :
    accepts L (k+1) h = true ↔
      accepts L k h = true ∨ ∃ b, accepts L k (next L h b) = true := by
  simp [accepts]

theorem sound {h : I → ℤ} {k : ℕ} (ok : accepts L k h = true) : Sat L h := by
  induction k generalizing h with
  | zero =>
    rw [accepts, decide_eq_true_eq] at ok
    obtain ⟨b, hb⟩ := ok
    exact ⟨-digit b, hb⟩
  | succ k ih =>
    rcases (accepts_succ L k h).mp ok with prev | ⟨b, hb⟩
    · exact ih prev
    obtain ⟨x, hx⟩ := ih hb
    exact ⟨_, (digit_step L h b x).mp hx⟩

theorem small_solution {h : I → ℤ} {k : ℕ} (ok : accepts L k h = true) :
    ∃ x, (∀ i, h i ≤ L i x) ∧ ∀ j, (x j).natAbs < 2^(k+1) := by
  induction k generalizing h with
  | zero =>
    rw [accepts, decide_eq_true_eq] at ok
    obtain ⟨b, hb⟩ := ok
    refine ⟨-digit b, hb, fun j => ?_⟩
    simp only [Pi.neg_apply, digit]
    split <;> decide
  | succ k ih =>
    rw [pow_succ _ (k+1)]
    rcases (accepts_succ L k h).mp ok with prev | ⟨b, hb⟩
    · obtain ⟨x, hx, hm⟩ := ih prev
      exact ⟨x, hx, fun j => by have := hm j; omega⟩
    obtain ⟨x, hx, hm⟩ := ih hb
    refine ⟨_, (digit_step L h b x).mp hx, fun j => ?_⟩
    have := hm j
    simp only [Pi.add_apply, digit]
    split <;> omega

private theorem complete_aux {h : I → ℤ} (k : ℕ) (x : D → ℤ)
    (sat : ∀ i, h i ≤ L i x) (size : ∀ j, -(k : ℤ)-1 ≤ x j ∧ x j ≤ k) :
    accepts L k h = true := by
  induction k generalizing h x with
  | zero =>
    rw [accepts, decide_eq_true_eq]
    let b := fun j => decide (x j = -1)
    have he : -digit b = x := by
      funext j
      have := size j
      simp only [Pi.neg_apply, digit, b, decide_eq_true_eq]
      split <;> omega
    exact ⟨b, he.symm ▸ sat⟩
  | succ k ih =>
    let b := fun j => decide (x j % 2 = 1)
    let y := fun j => x j / 2
    have he : y + y + digit b = x := by
      funext j
      simp only [Pi.add_apply, y, digit, b, decide_eq_true_eq]
      split <;> omega
    rw [accepts_succ]
    refine Or.inr ⟨b, ih y ((digit_step L h b y).mpr (by rwa [he])) ?_⟩
    intro j
    have := size j
    unfold y
    omega

theorem complete {h : I → ℤ} (sat : Sat L h) : ∃ k, accepts L k h = true := by
  obtain ⟨x, hx⟩ := sat
  let m := univ.sup fun j => (x j).natAbs
  refine ⟨m, complete_aux L m x hx ?_⟩
  intro j
  have : (x j).natAbs ≤ m := le_sup (f := fun i => (x i).natAbs) (mem_univ j)
  omega

/-- The box radius depends only on the instance. -/
def radius (h : I → ℤ) : ℕ :=
  max (univ.sup fun i => (h i).natAbs)
      (univ.sup fun p : I × (D → Bool) => (L p.1 (digit p.2)).natAbs)

variable [DecidableEq I]

private def space (m : ℕ) : Finset (I → ℤ) :=
  Fintype.piFinset fun _ => Icc (-(m : ℤ)) (m : ℤ)

private theorem contains (h : I → ℤ) : h ∈ space (radius L h) := by
  rw [space, Fintype.mem_piFinset]
  intro i
  rw [mem_Icc]
  have hi : (h i).natAbs ≤ radius L h :=
    le_trans (le_sup (f := fun j => (h j).natAbs) (mem_univ i)) (le_max_left _ _)
  omega

private theorem closed (h : I → ℤ) {a : I → ℤ} (ha : a ∈ space (radius L h))
    (b : D → Bool) : next L a b ∈ space (radius L h) := by
  rw [space, Fintype.mem_piFinset] at ha ⊢
  intro i
  have hi := mem_Icc.mp (ha i)
  have hd : (L i (digit b)).natAbs ≤ radius L h :=
    le_trans (le_sup (f := fun p : I × (D → Bool) => (L p.1 (digit p.2)).natAbs)
      (mem_univ (i, b))) (le_max_right _ _)
  rw [mem_Icc]
  unfold next
  omega

omit [DecidableEq I] in
private theorem mono {a : I → ℤ} {j k : ℕ} (le : j ≤ k) (hj : accepts L j a = true) :
    accepts L k a = true := by
  induction le with
  | refl => exact hj
  | step _ ih => exact (accepts_succ L _ _).mpr (.inl ih)

omit [DecidableEq I] in
/-- A finite ascending chain that really adds an element at every step
cannot have more strict steps than the size of its ambient set. -/
private theorem plateau (S : Finset (I → ℤ)) :
    ∃ k ≤ S.card, ∀ a ∈ S, accepts L (k+1) a = true → accepts L k a = true := by
  let G := fun j => S.filter fun a => accepts L j a = true
  by_contra! bad
  have growth (j : ℕ) (hj : j ≤ S.card) : (G j).card < (G (j+1)).card := by
    apply card_lt_card
    have sub : G j ⊆ G (j+1) := by
      intro a ha
      obtain ⟨hS, h⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨hS, mono L (Nat.le_succ j) h⟩
    apply (ssubset_iff_of_subset sub).mpr
    obtain ⟨a, ha, ht, hf⟩ := bad j hj
    exact ⟨a, mem_filter.mpr ⟨ha, ht⟩, fun h => by simpa [hf] using (mem_filter.mp h).2⟩
  have bound (j : ℕ) (hj : j ≤ S.card+1) : j ≤ (G j).card := by
    induction j with
    | zero => omega
    | succ j ih =>
      have := growth j (by omega)
      have := ih (by omega)
      omega
  have := bound (S.card+1) le_rfl
  have ub : (G (S.card+1)).card ≤ S.card := card_le_card (filter_subset _ _)
  omega

/-- A closed finite search space lets us bound the required number of digits. -/
theorem short (h : I → ℤ) (hs : Sat L h) :
    accepts L (space (I := I) (radius L h)).card h = true := by
  let S := space (I := I) (radius L h)
  obtain ⟨k, hk, hb⟩ := plateau L S
  have shorten (j : ℕ) (a : I → ℤ) (ha : a ∈ S) (ok : accepts L j a = true) :
      accepts L k a = true := by
    induction j generalizing a with
    | zero => exact mono L (Nat.zero_le k) ok
    | succ j ih =>
      rcases (accepts_succ L j a).mp ok with yes | ⟨b, yes⟩
      · exact ih a ha yes
      exact hb a ha ((accepts_succ L k a).mpr (.inr ⟨b, ih _ (closed L h ha b) yes⟩))
  obtain ⟨j, hj⟩ := complete L hs
  exact mono L hk (shorten j h (contains L h) hj)

/-- No search over an unbounded set is used in this function. -/
def check (h : I → ℤ) : Bool :=
  accepts L ((2 * radius L h + 1) ^ Fintype.card I) h

omit [DecidableEq I] in
theorem check_iff (h : I → ℤ) : check L h = true ↔ Sat L h := by
  classical
  refine ⟨sound L, fun hs => ?_⟩
  have hcard (m : ℕ) : (space (I := I) m).card = (2*m+1)^Fintype.card I := by
    simp only [space, Fintype.card_piFinset, Int.card_Icc, prod_const, card_univ]
    congr 1
    omega
  simpa only [hcard, check] using short L h hs

end SLC.Feasibility
