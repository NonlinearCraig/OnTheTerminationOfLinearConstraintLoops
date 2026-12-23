import SLC.Paper.TimedRowsCompile
import Mathlib.Data.Fintype.BigOperators

/-!
# Output bounds for Lemma 53

Each matrix power has its own column register. Input entries are only
copied, signed or used as offsets. Coordinates of a single dot product
are distinct, so the bit estimate does not depend on the matrix sizes.
-/

namespace SLC.TimedRows

namespace Form

variable {C : Type} {a b : ℕ} {f g : Form C}

def Small (f : Form C) (a : ℕ) : Prop :=
  (∀ j, (f.coeff j).natAbs ≤ a) ∧ f.offset.natAbs ≤ a

theorem Small.mono (hf : f.Small a) (h : a ≤ b) : f.Small b :=
  ⟨fun j => (hf.1 j).trans h,hf.2.trans h⟩

theorem Small.add (hf : f.Small a) (hg : g.Small b) : (f.add g).Small (a+b) :=
  ⟨fun j => (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hf.1 j) (hg.1 j)),
    (Int.natAbs_add_le _ _).trans (Nat.add_le_add hf.2 hg.2)⟩

theorem Small.sub (hf : f.Small a) (hg : g.Small b) : (f.sub g).Small (a+b) :=
  ⟨fun j => (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (hf.1 j) (hg.1 j)),
    (Int.natAbs_sub_le _ _).trans (Nat.add_le_add hf.2 hg.2)⟩

theorem Small.scale (hf : f.Small a) (z : ℤ) : (scale z f).Small (z.natAbs*a) := by
  simp only [Small,Form.scale,Int.natAbs_mul]
  exact ⟨fun j => Nat.mul_le_mul_left _ (hf.1 j),Nat.mul_le_mul_left _ hf.2⟩

theorem small_num (z : ℤ) : (num z : Form C).Small z.natAbs :=
  ⟨fun _ => Nat.zero_le _,le_rfl⟩

variable [DecidableEq C]

theorem small_var (i : C) : (var i).Small 1 := by
  refine ⟨fun j => ?_,Nat.zero_le _⟩
  simp only [var]
  split <;> decide

theorem small_weighted {I : Type} [Fintype I] {w : I → ℤ} {col : I → C}
    (hw : ∀ i, (w i).natAbs ≤ a) (inj : Function.Injective col) :
    (weighted w col).Small a := by
  refine ⟨fun j => ?_,Nat.zero_le _⟩
  by_cases h : ∃ i, col i = j
  · obtain ⟨i,rfl⟩ := h
    simp only [weighted]
    rw [Finset.sum_eq_single i]
    · simpa [var] using hw i
    · intro d _ ne
      have hn : col d ≠ col i := fun he => ne (inj he)
      simp [var,hn]
    · simp
  · simp only [weighted]
    rw [Finset.sum_eq_zero]
    · exact Nat.zero_le _
    · intro d _
      have hn : col d ≠ j := fun he => h ⟨d,he⟩
      simp [var,hn]

end Form

namespace System

open Form

variable (S : System)

def total : ℕ := ∑ i, (S.term i).dim

def cols : ℕ := 3 + S.n + S.m + S.total

def guardsCount : ℕ := 5 + 2*(S.total + S.m + S.r)

theorem dimensions :
    Fintype.card S.Col = S.cols ∧ Fintype.card S.Row = S.guardsCount := by
  simp [Col,Row,Test,Request,Y,Local,cols,total,guardsCount]
  omega

/-- Magnitude bound for all input integers, including exponents. -/
structure Fits (b : ℕ) : Prop where
  exp : ∀ i, (S.term i).e < 2^b
  left : ∀ i j, ((S.term i).a j).natAbs < 2^b
  right : ∀ i j, ((S.term i).b j).natAbs < 2^b
  mat : ∀ i j d, ((S.term i).M j d).natAbs < 2^b
  weight : ∀ r i, (S.weight r i).natAbs < 2^b
  rhs : ∀ r, (S.rhs r).natAbs < 2^b

variable {S} {b : ℕ}

theorem Fits.k_le (hb : S.Fits b) : S.k ≤ 2^b :=
  max_le (Nat.pow_pos (by decide)) (Finset.sup_le fun i _ => (hb.exp i).le)

private theorem v_inj (S : System) : Function.Injective S.v := by
  intro i j eq
  simpa [v] using eq

private theorem y_inj (S : System) (i : Fin S.m) : Function.Injective (S.y i) := by
  intro j d eq
  simpa [y] using eq

private theorem small_arg (S : System) (i : Fin S.m) : (S.argForm i).Small 1 := by
  unfold argForm
  split
  · exact small_num _
  · exact small_var _

private theorem small_residual (hb : S.Fits b) (r : S.Request) :
    (S.residualForm r).Small (2*2^b) := by
  have pos : 1 ≤ (2 : ℕ)^b := Nat.pow_pos (by decide)
  rcases r with (⟨i,j⟩|i|r)
  · apply ((small_var _).sub ((small_arg S i).scale ((S.term i).b j))).mono
    rw [mul_one]
    have := hb.right i j
    omega
  · apply ((small_var _).sub (small_weighted (fun j => (hb.left i j).le) (y_inj S i))).mono
    omega
  · apply ((small_weighted (fun i => (hb.weight r i).le) (v_inj S)).sub
      (small_num (S.rhs r))).mono
    have := hb.rhs r
    omega

private theorem small_signed (hb : S.Fits b) (t : S.Test) :
    (S.signedForm t).Small (2*2^b) := by
  unfold signedForm
  split
  · simpa using (small_residual hb t.1).scale (-1)
  · exact small_residual hb t.1

private theorem small_slack (hb : S.Fits b) (t : S.Test) :
    (S.slackForm (S.time t)).Small (1 + 2*2^b + (2^b)^2) := by
  have h := (S.time_le t).trans hb.k_le
  apply (((small_var _).sub ((small_var _).scale (2*(S.time t : ℤ)))).add
    ((small_var _).scale ((S.time t : ℤ)^2))).mono
  simp only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow,mul_one]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 2 h) 1) (Nat.pow_le_pow_left h 2)

def bound (b : ℕ) := 1 + 4*2^b + (2^b)^2

theorem small_guard (hb : S.Fits b) (r : S.Row) : (S.guards r).Small (bound b) := by
  have pos : 1 ≤ (2 : ℕ)^b := Nat.pow_pos (by decide)
  have hk := hb.k_le
  unfold bound
  rcases r with (j|t)
  · have a : (num 1 : Form S.Col).Small 1 := small_num _
    have neg (i : S.Col) : (scale (-1) (var i)).Small 1 := by
      simpa using (small_var i).scale (-1)
    have mul (i : S.Col) : (scale S.k (var i)).Small S.k := by
      simpa using (small_var i).scale S.k
    fin_cases j
    · exact (a.sub (small_var S.h)).mono (by omega)
    · exact (neg S.p).mono (by omega)
    · exact ((small_var S.p).sub (mul S.h)).mono (by omega)
    · exact (neg S.q).mono (by omega)
    · exact ((small_var S.q).sub (mul S.p)).mono (by omega)
  · exact ((small_signed hb t).sub (small_slack hb t)).mono (by omega)

theorem small_update (hb : S.Fits b) (c : S.Col) : (S.updates c).Small (bound b) := by
  have pos : 1 ≤ (2 : ℕ)^b := Nat.pow_pos (by decide)
  have large : 4 ≤ bound b := by unfold bound; omega
  rcases c with (j|j|i|⟨i,d⟩)
  · have twice : (scale 2 (var S.p)).Small 2 := (small_var S.p).scale 2
    fin_cases j
    · exact (small_var S.h).mono (by omega)
    · exact ((small_var S.p).add (small_var S.h)).mono (by omega)
    · exact (((small_var S.q).add twice).add (small_var S.h)).mono large
  · exact (small_var (S.x j)).mono (by omega)
  · exact (small_var (S.v i)).mono (by omega)
  · exact (small_weighted (fun l => (hb.mat i d l).le) (y_inj S i)).mono (by unfold bound; omega)

theorem bit_bound (b : ℕ) : bound b < 2^(2*b+3) := by
  have pos : 1 ≤ (2 : ℕ)^b := Nat.pow_pos (by decide)
  have large : 2^b ≤ ((2 : ℕ)^b)^2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_right _ pos
  rw [pow_add,mul_comm 2 b,pow_mul,show (2 : ℕ)^3 = 8 from rfl,bound]
  omega

end System
end SLC.TimedRows
