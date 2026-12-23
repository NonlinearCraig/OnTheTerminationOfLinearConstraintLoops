import SLC.Paper.TimedRowsClock
import SLC.Selectors

/-!
# The square tiling problem and its row-major listing, Theorem 48

The horizontal rule is read left to right and the vertical rule top to
bottom. A single designated tile occupies all four corners.
-/

namespace SLC.Tiling

structure Table (b : ℕ) where
  H : Fin b → Fin b → Bool
  V : Fin b → Fin b → Bool
  corner : Fin b

def N (W : ℕ) := W^2

abbrev End (W j : ℕ) := j = 0 ∨ j+1 = W

variable {W b : ℕ} (T : Table b)

/-- The square with row and column numbers starting at zero. -/
def Tiled (W : ℕ) : Prop :=
  ∃ a : ℕ → ℕ → Fin b, ∀ r < W, ∀ c < W,
    (c+1 < W → T.H (a r c) (a r (c+1)) = true) ∧
    (r+1 < W → T.V (a r c) (a (r+1) c) = true) ∧
    (End W r → End W c → a r c = T.corner)

/-- A one-dimensional reading of the same data. The values beyond the
square are ignored. -/
def Listing (W : ℕ) (d : ℕ → Fin b) : Prop :=
  ∀ j < N W, (j%W + 1 < W → T.H (d j) (d (j+1)) = true) ∧
    (j/W + 1 < W → T.V (d j) (d (j+W)) = true) ∧
    (End W (j/W) → End W (j%W) → d j = T.corner)

theorem side_lt (hw : 2 ≤ W) : W < N W := by
  unfold N
  nlinarith

theorem at_index {r c : ℕ} (hr : r < W) (hc : c < W) : W*r+c < N W := by
  have h := Nat.mul_le_mul_left W (show r+1 ≤ W from hr)
  rw [Nat.mul_add,Nat.mul_one] at h
  unfold N
  rw [sq]
  omega

theorem row_lt {j : ℕ} (hw : 2 ≤ W) (hj : j < N W) : j/W < W :=
  (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [N,sq] using hj)

theorem location {r c : ℕ} (hc : c < W) :
    (W*r+c)/W = r ∧ (W*r+c)%W = c := by
  rw [Nat.add_comm (W*r),Nat.add_mul_div_left _ _ (by omega : 0 < W),
    Nat.add_mul_mod_self_left,Nat.div_eq_of_lt hc,Nat.mod_eq_of_lt hc,Nat.zero_add]
  exact ⟨rfl,rfl⟩

theorem across {j : ℕ} (hw : 2 ≤ W) (hj : j < N W) (hc : j%W + 1 < W) :
    j+1 < N W ∧ (j+1)/W = j/W ∧ (j+1)%W = j%W+1 := by
  have h := at_index (row_lt hw hj) hc
  have d := location (r := j/W) hc
  have eq : W*(j/W)+(j%W+1) = j+1 := by rw [← Nat.add_assoc,Nat.div_add_mod]
  rw [eq] at h d
  exact ⟨h,d⟩

theorem down {j : ℕ} (hw : 2 ≤ W) (hr : j/W + 1 < W) :
    j+W < N W ∧ (j+W)/W = j/W+1 ∧ (j+W)%W = j%W := by
  have hc := Nat.mod_lt j (by omega : 0 < W)
  have h := at_index hr hc
  have d := location (r := j/W+1) hc
  have eq : W*(j/W+1)+j%W = j+W := by
    rw [Nat.mul_add,Nat.mul_one,Nat.add_right_comm,Nat.div_add_mod]
  rw [eq] at h d
  exact ⟨h,d⟩

theorem listing_iff (hw : 2 ≤ W) : Tiled T W ↔ ∃ d, Listing T W d := by
  constructor
  · rintro ⟨a,rules⟩
    refine ⟨fun j => a (j/W) (j%W),fun j hj => ?_⟩
    obtain ⟨h,v,c⟩ := rules _ (row_lt hw hj) _ (Nat.mod_lt j (by omega : 0 < W))
    refine ⟨fun hc => ?_,fun hr => ?_,c⟩
    · obtain ⟨_,r',c'⟩ := across hw hj hc
      dsimp only
      rw [r',c']
      exact h hc
    · obtain ⟨_,r',c'⟩ := down hw hr
      dsimp only
      rw [r',c']
      exact v hr
  · rintro ⟨d,rules⟩
    refine ⟨fun r c => d (W*r+c),fun r hr c hc => ?_⟩
    have h := rules _ (at_index hr hc)
    obtain ⟨r',c'⟩ := location (r := r) hc
    rw [r',c'] at h
    dsimp only
    rw [← Nat.add_assoc,Nat.mul_add,Nat.mul_one,Nat.add_right_comm (W*r) W c]
    exact h

open Selectors

def bit (a : ℤ) := 0 ≤ a ∧ a ≤ 1

def box (u : Vec b) := ∀ i, bit (u i)

def digit (u : Vec b) : ℤ := ∑ i : Fin b, (i.val : ℤ) * u i

theorem box_hot (i : Fin b) : box (hot i) := by
  intro j
  unfold bit hot
  split <;> decide

@[simp] theorem digit_hot (i : Fin b) : digit (hot i) = i.val := by
  simp [digit,hot]

@[simp] theorem digit_zero : digit (0 : Vec b) = 0 := by simp [digit]

/-- Uniqueness of the digit and quotient for integer registers. -/
theorem peel {i j : Fin b} {x y : ℤ}
    (h : (b : ℤ)*x+i.val = (b : ℤ)*y+j.val) : i = j ∧ x = y := by
  have e : x = y := by
    rcases lt_trichotomy x y with h'|h'|h'
    · have le := mul_le_mul_of_nonneg_left (show x+1 ≤ y by omega) (Int.natCast_nonneg b)
      rw [mul_add,mul_one] at le
      omega
    · exact h'
    · have le := mul_le_mul_of_nonneg_left (show y+1 ≤ x by omega) (Int.natCast_nonneg b)
      rw [mul_add,mul_one] at le
      omega
  subst y
  exact ⟨Fin.ext (by omega),rfl⟩

def near (a c slack : ℤ) := a ≤ c+slack ∧ c ≤ a+slack

@[simp] theorem near_zero (a c : ℤ) : near a c 0 ↔ a = c := by unfold near; omega

structure Axis where
  a : ℤ
  f : ℤ
  l : ℤ

namespace Axis

def Normal (W : ℕ) (u : Axis) : Prop :=
  0 ≤ u.a ∧ u.a ≤ (W : ℤ)-1 ∧ bit u.f ∧ bit u.l

def Flags (W : ℕ) (u : Axis) (s : ℤ) : Prop :=
  1-u.f ≤ u.a+s ∧ u.a ≤ ((W : ℤ)-1)*(1-u.f)+s ∧
  ((W : ℤ)-1)*u.l ≤ u.a+s ∧ u.a ≤ (W : ℤ)-2+u.l+s

def mark (W j : ℕ) : Axis := ⟨j,if j = 0 then 1 else 0,if j+1 = W then 1 else 0⟩

theorem mark_valid {j : ℕ} (hj : j < W) :
    Normal W (mark W j) ∧ Flags W (mark W j) 0 := by
  unfold Normal Flags mark bit
  split_ifs <;> simp <;> omega

theorem force {u : Axis} (hn : Normal W u) (hf : Flags W u 0) :
    u = mark W u.a.toNat := by
  obtain ⟨a,f,l⟩ := u
  simp only [Normal,Flags,bit] at hn hf
  have h : (f = 0 ∨ f = 1) ∧ (l = 0 ∨ l = 1) := by omega
  simp only [mark,Axis.mk.injEq]
  rcases h with ⟨rfl|rfl,rfl|rfl⟩ <;> simp at * <;> omega

theorem as_index {u : Axis} (hn : Normal W u) (hf : Flags W u 0) :
    ∃ j < W, u = mark W j := ⟨u.a.toNat,by unfold Normal at hn; omega, force hn hf⟩

theorem end_value (hw : 2 ≤ W) {j : ℕ} (hj : j < W) :
    (mark W j).f + (mark W j).l = if End W j then 1 else 0 := by
  simp only [mark,End]
  split_ifs <;> omega

end Axis
end SLC.Tiling
