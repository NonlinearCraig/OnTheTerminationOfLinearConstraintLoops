import SLC.Paper.BoundedGraphSelectors
import Mathlib.Tactic.Linarith

/-!
# Explicit relaxation bounds for inactive transition rows

Two base-b pushes bound every output on every branch, including the
branches whose nearest digits disagree with the actual selectors.
-/

namespace SLC.BoundedGraph.Tape

variable {Q b s : ℕ}

def radius (Q b s : ℕ) : ℕ := Q+b+b^s+H Q b s+1

def relax (Q b s : ℕ) : ℤ := 2*((b : ℤ)+1)*((b : ℤ)+1)*radius Q b s

private theorem bound {m : ℕ} (i : Fin m) (h : m ≤ radius Q b s) :
    |(i.val : ℤ)| ≤ (radius Q b s : ℤ) := by
  rw [abs_le]
  omega

theorem scaled {u v r : ℤ} (p : |u| ≤ r) (q : |v| ≤ r) :
    |u + (b : ℤ)*v| ≤ ((b : ℤ)+1)*r := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg b)]
  linarith only [p,mul_le_mul_of_nonneg_left q (Int.natCast_nonneg b)]

theorem grow {u r : ℤ} (b : ℕ) (p : |u| ≤ r) :
    |u| ≤ ((b : ℤ)+1)*r := by
  have q := mul_nonneg (Int.natCast_nonneg b) ((abs_nonneg _).trans p)
  linarith only [q,p]

def limit (Q b s : ℕ) := ((b : ℤ)+1)*(((b : ℤ)+1)*radius Q b s)

private theorem record_bound (x : State Q b s) (f : Option Field) :
    |record x f| ≤ limit Q b s := by
  unfold limit
  apply grow
  rcases f with _|(_|_|_|_) <;> simp only [record,data]
  · apply grow; apply bound; unfold radius; omega
  · apply grow; apply bound; unfold radius; omega
  · apply grow; apply bound; unfold radius; omega
  · apply scaled <;> apply bound <;> unfold radius <;> omega
  · apply scaled <;> apply bound <;> unfold radius <;> omega

private theorem write_bound (x : Vector Q b) (hl : |x .left| ≤ (radius Q b s : ℤ))
    (hr : |x .right| ≤ (radius Q b s : ℤ)) (k : Key Q b) (q : Fin Q)
    (c : Fin b) (d : Direction) (f : Field) :
    |write k q c d (x .left) (x .right) f| ≤ limit Q b s := by
  have digit (i : Fin b) := bound (Q := Q) (b := b) (s := s) i (by unfold radius; omega)
  have twice (i : Fin b) (j : ℤ) (hj : |j| ≤ (radius Q b s : ℤ)) :
      |(b : ℤ)*(i.val + (b : ℤ)*j)+c.val| ≤ limit Q b s := by
    rw [add_comm]
    exact scaled (grow b (digit c)) (scaled (digit i) hj)
  cases f with
  | control => exact grow b (grow b (bound q (by unfold radius; omega)))
  | head =>
    cases d
    · exact grow b (grow b (digit k.2.2.1))
    · exact grow b (grow b (digit k.2.2.2))
    · exact grow b (grow b (digit c))
  | left =>
    cases d
    · exact grow b (grow b hl)
    · exact twice k.2.2.1 _ hl
    · exact grow b (scaled (digit k.2.2.1) hl)
  | right =>
    cases d
    · exact twice k.2.2.2 _ hr
    · exact grow b (grow b hr)
    · exact grow b (scaled (digit k.2.2.2) hr)

variable (M : Machine Q b) (init : Config Q b s)

theorem target_bound (x : Vector Q b) (k : Key Q b) (f : Option Field)
    (hl : |x .left| ≤ (radius Q b s : ℤ)) (hr : |x .right| ≤ (radius Q b s : ℤ))
    (ht : |x .time - 1| ≤ (radius Q b s : ℤ)) :
    |target M init k x f| ≤ limit Q b s := by
  unfold target
  cases action M k with
  | reject =>
    change |(-1 : ℤ)| ≤ limit Q b s
    apply grow; apply grow
    rw [abs_le]
    unfold radius
    omega
  | accept => exact record_bound _ _
  | move q c d =>
    cases f with
    | some i => exact write_bound x hl hr k q c d i
    | none => exact grow b (grow b ht)

theorem inactive (x y : State Q b s) (k : Key Q b) (f : Option Field) :
    |observe (pack y) f - target M init k (pack x) f| ≤ relax Q b s := by
  rw [observe_pack]
  apply (abs_sub _ _).trans
  have eq : relax Q b s = limit Q b s + limit Q b s := by
    unfold relax limit
    ring
  rw [eq]
  refine add_le_add (record_bound y f) (target_bound M init (pack x) k f ?_ ?_ ?_)
  · exact bound x.1.2.1 (by unfold radius; omega)
  · exact bound x.1.2.2 (by unfold radius; omega)
  · rw [pack,abs_le]; have := x.2.isLt; unfold radius; omega

def Guarded (x y : Vector Q b) : Prop :=
  Guard s x ∧ Guard s y ∧ ∀ k f,
    |observe y f - target M init k x f| ≤ relax Q b s * (1 - x (.sel k))

theorem guarded_iff (x y : State Q b s) :
    Guarded M init (pack x) (pack y) ↔ Edge M init x y := by
  rw [← update_iff]
  constructor
  · rintro ⟨_,_,g⟩
    funext i
    have h := g x.1.1 i
    rw [show pack x (.sel x.1.1) = 1 from if_pos rfl,sub_self,mul_zero,
        abs_nonpos_iff,sub_eq_zero] at h
    exact h
  · intro eq
    refine ⟨packed _,packed _,fun k f => ?_⟩
    by_cases active : k = x.1.1
    · subst k
      rw [show pack x (.sel x.1.1) = 1 from if_pos rfl,eq,sub_self,abs_zero,
        sub_self,mul_zero]
    · rw [show pack x (.sel k) = 0 from if_neg active,sub_zero,mul_one]
      exact inactive M init x y k f

end SLC.BoundedGraph.Tape
