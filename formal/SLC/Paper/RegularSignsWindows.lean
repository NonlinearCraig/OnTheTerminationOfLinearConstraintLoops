import SLC.Paper.RegularSignsLayer
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Polynomial equations as overlapping homogeneous windows

For degree at most l+1 the window contains l+1 consecutive blocks.
There are exactly (l+1)k scalar entries. Equation rows use the last
block of the successor for the highest shift.
-/

namespace SLC.RegularSigns.Windows
open Finset Rate

variable {l k : ℕ} {I : Type}

abbrev State (l k : ℕ) := Fin ((l+1)*k) → ℝ
abbrev Matrix (I : Type) (l k : ℕ) := I → Fin (l+2) → Fin k → ℝ

def Solves (T : Matrix I l k) (u : ℕ → Fin k → ℝ) : Prop :=
  ∀ n i, (∑ t, ∑ j, T i t j * u (n+t.val) j) = 0

def index (t : Fin (l+1)) (j : Fin k) : Fin ((l+1)*k) := finProdFinEquiv (t,j)

def slide (l : ℕ) (u : ℕ → Fin k → ℝ) (n : ℕ) : State l k := fun a =>
  let p : Fin (l+1) × Fin k := finProdFinEquiv.symm a
  u (n+p.1.val) p.2

theorem slide_index (u : ℕ → Fin k → ℝ) (n : ℕ) (t : Fin (l+1)) (j : Fin k) :
    slide l u n (index t j) = u (n+t.val) j := by simp [slide,index]

def read (z : ℕ → State l k) (n : ℕ) (j : Fin k) := z n (index (0 : Fin (l+1)) j)

noncomputable def cell (t : Fin (l+1)) (j : Fin k) : State l k →ₗ[ℝ] ℝ := coordinate (index t j)

noncomputable def first (G : Fin (l+2) → Fin k → ℝ) : State l k →ₗ[ℝ] ℝ where
  toFun x := ∑ t : Fin (l+1), ∑ j, G t.castSucc j * x (index t j)
  map_add' x y := by simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

noncomputable def last (G : Fin (l+2) → Fin k → ℝ) : State l k →ₗ[ℝ] ℝ where
  toFun y := ∑ j, G (Fin.last (l+1)) j * y (index (Fin.last l) j)
  map_add' x y := by simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem evaluate (T : Matrix I l k) (u : ℕ → Fin k → ℝ) (i : I) (n : ℕ) :
    first (T i) (slide l u n) + last (T i) (slide l u (n+1)) =
      ∑ t, ∑ j, T i t j * u (n+t.val) j := by
  rw [Fin.sum_univ_castSucc]
  simp only [first,last,LinearMap.coe_mk,AddHom.coe_mk,slide_index,Fin.val_castSucc,
    Fin.val_last,show n+1+l=n+(l+1) by omega]

abbrev Row (I : Type) (l k : ℕ) := Fin ((l+1)*k) ⊕ Bool × (I ⊕ Fin l × Fin k)

noncomputable def lhs (T : Matrix I l k) : I ⊕ Fin l × Fin k → State l k →ₗ[ℝ] ℝ :=
  Sum.elim (fun i => first (T i)) (fun p => cell p.1.succ p.2)

noncomputable def rhs (T : Matrix I l k) : I ⊕ Fin l × Fin k → State l k →ₗ[ℝ] ℝ :=
  Sum.elim (fun i => last (T i)) (fun p => -(cell p.1.castSucc p.2))

noncomputable def U (T : Matrix I l k) : Row I l k → State l k →ₗ[ℝ] ℝ :=
  Sum.elim coordinate (fun p => if p.1 then lhs T p.2 else -lhs T p.2)

noncomputable def V (T : Matrix I l k) : Row I l k → State l k →ₗ[ℝ] ℝ :=
  Sum.elim (fun _ => 0) (fun p => if p.1 then rhs T p.2 else -rhs T p.2)

theorem rows (T : Matrix I l k) : NonnegativeRows (U T) (V T) :=
  fun j => ⟨.inl j,fun _ => rfl,rfl⟩

theorem edge (T : Matrix I l k) (x y : State l k) :
    Feasible (U T) (V T) x y ↔ (∀ a, 0 ≤ x a) ∧
      (∀ i, first (T i) x + last (T i) y = 0) ∧
      ∀ t : Fin l, ∀ j, x (index t.succ j) = y (index t.castSucc j) := by
  constructor
  · intro h
    have eq (q) : lhs T q x + rhs T q y = 0 := by
      have a : 0 ≤ lhs T q x + rhs T q y := h (.inr (true,q))
      have b : 0 ≤ -lhs T q x + -rhs T q y := h (.inr (false,q))
      linarith only [a,b]
    exact ⟨h.nonnegative (rows T),fun i => eq (.inl i),
      fun t j => sub_eq_zero.mp (eq (.inr (t,j)))⟩
  rintro ⟨nn,eq,shift⟩ q
  have all (p) : lhs T p x + rhs T p y = 0 := by
    rcases p with i|⟨t,j⟩
    · exact eq i
    exact sub_eq_zero.mpr (shift t j)
  rcases q with a|⟨b,p⟩
  · change 0 ≤ x a + 0
    simpa using nn a
  cases b
  · change 0 ≤ -lhs T p x + -rhs T p y
    linarith only [all p]
  exact (all p).ge

theorem pack_run {T : Matrix I l k} {u : ℕ → Fin k → ℝ} (h : Solves T u)
    (nn : ∀ n j, 0 ≤ u n j) (n : ℕ) :
    Feasible (U T) (V T) (slide l u n) (slide l u (n+1)) := by
  rw [edge]
  refine ⟨fun i => nn _ _,fun i => (evaluate T u i n).trans (h n i),fun t j => ?_⟩
  rw [slide_index,slide_index,Fin.val_castSucc,Fin.val_succ,show n+(t.val+1)=n+1+t.val by omega]

theorem recover {T : Matrix I l k} {z : ℕ → State l k}
    (run : ∀ n, Feasible (U T) (V T) (z n) (z (n+1))) :
    z = slide l (read z) ∧ Solves T (read z) := by
  have agree (n : ℕ) (t : Fin (l+1)) (j : Fin k) : z n (index t j) = read z (n+t.val) j := by
    induction t using Fin.induction generalizing n with
    | zero => rfl
    | succ t ih =>
      rw [((edge T _ _).mp (run n)).2.2,ih,Fin.val_castSucc,Fin.val_succ,
        show n+1+t.val=n+(t.val+1) by omega]
  have eq : z = slide l (read z) := by
    funext n a
    obtain ⟨⟨t,j⟩,rfl⟩ := finProdFinEquiv.surjective a
    change z n (index t j) = slide l (read z) n (index t j)
    rw [slide_index,agree]
  refine ⟨eq,fun n i => ?_⟩
  rw [← evaluate,← eq]
  exact ((edge T _ _).mp (run n)).2.1 i

end SLC.RegularSigns.Windows
