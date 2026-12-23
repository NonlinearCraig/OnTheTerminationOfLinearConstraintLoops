import SLC.Numbering
import SLC.RowMatrices
import Mathlib.Tactic.Ring

/-!
# Primitive recursive compilation of an affine family of offsets

The control graph, dimensions, guards and linear update are fixed.
Only the offsets vary. Each entry of the compiled matrices is affine
in the natural parameter, with arbitrary signed coefficients.
-/

namespace SLC.AffineRows

open SLC.Selectors (Graph unpack)
open SLC.Numeric (Offset)
open Finset

variable {V : Type} {n v m d k r : ℕ}

def Affine (f : ℕ → ℤ) : Prop :=
  ∀ a, f a = f 0 + (a : ℤ) * (f 1 - f 0)

private theorem fixed {f : ℕ → ℤ} (h : ∀ a, f a = f 0) : Affine f := by
  intro a
  rw [h a,h 1]
  simp

private theorem Affine.neg {f : ℕ → ℤ} (h : Affine f) : Affine fun a => -f a := by
  intro a
  dsimp only
  rw [h a]
  ring

private theorem update (G : Graph v m d k) (g : ℕ → Fin m → Vec d)
    (h : ∀ e i, Affine fun a => g a e i) (i : Fin d) (u : Vec (m+d) × Vec (m+d)) :
    Affine fun a => (unpack u.2).2 i - ((∑ j, G.L i j * (unpack u.1).2 j) +
      ∑ e, (unpack u.1).1 e * g a e i) := by
  intro a
  have eq : (∑ e, (unpack u.1).1 e * g a e i) =
      (∑ e, (unpack u.1).1 e * g 0 e i) + (a : ℤ) *
        ((∑ e, (unpack u.1).1 e * g 1 e i) - ∑ e, (unpack u.1).1 e * g 0 e i) := by
    rw [← sum_sub_distrib,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    have hs := h e i a
    dsimp only at hs
    rw [hs]
    ring
  dsimp only
  rw [eq]
  ring

/-- The only changing rows are the two orientations of the update equations. -/
theorem lhs_affine (G : Graph v m d k) (g : ℕ → Fin m → Vec d)
    (h : ∀ e i, Affine fun a => g a e i) (u : Vec (m+d) × Vec (m+d))
    (i : Fin ((m+2+k + (m+2+k)) + ((d+d) + (v+v)))) :
    Affine fun a => ({ G with offset := g a }).toRows.lhs i u := by
  cases i using Fin.addCases with
  | left i =>
    change Affine fun a => (Fin.append _ _ (i.castAdd ((d+d)+(v+v))) : Vec (m+d) × Vec (m+d) →+ ℤ) u
    simp only [Fin.append_left]
    exact fixed (fun _ => rfl)
  | right i =>
    change Affine fun a => (Fin.append _ _ (Fin.natAdd (m+2+k+(m+2+k)) i) : Vec (m+d) × Vec (m+d) →+ ℤ) u
    simp only [Fin.append_right]
    cases i using Fin.addCases with
    | right i =>
      change Affine fun a => (Fin.append _ _ (Fin.natAdd (d+d) i) : Vec (m+d) × Vec (m+d) →+ ℤ) u
      simp only [Fin.append_right]
      exact fixed (fun _ => rfl)
    | left i =>
      change Affine fun a => (Fin.append _ _ (i.castAdd (v+v)) : Vec (m+d) × Vec (m+d) →+ ℤ) u
      simp only [Fin.append_left]
      cases i using Fin.addCases with
      | left i =>
        change Affine fun a => (Fin.append _ _ (i.castAdd d) : Vec (m+d) × Vec (m+d) →+ ℤ) u
        simp only [Fin.append_left]
        exact update G g h i u
      | right i =>
        change Affine fun a => (Fin.append _ _ (Fin.natAdd d i) : Vec (m+d) × Vec (m+d) →+ ℤ) u
        simp only [Fin.append_right,AddMonoidHom.neg_apply]
        exact (update G g h i u).neg


/-! ## Encoding signed affine functions by natural pairs -/

private theorem Affine.toNat_pr {f : ℕ → ℤ} (h : Affine f) :
    Primrec fun a => (f a).toNat := by
  let c := f 0
  let b := f 1 - f 0
  have pos := Primrec.nat_add.comp (Primrec.const c.toNat)
    (Primrec.nat_mul.comp Primrec.id (Primrec.const b.toNat))
  have neg := Primrec.nat_add.comp (Primrec.const (-c).toNat)
    (Primrec.nat_mul.comp Primrec.id (Primrec.const (-b).toNat))
  apply (Primrec.nat_sub.comp pos neg).of_eq
  intro a
  rw [h a]
  change (c.toNat + a * b.toNat) - ((-c).toNat + a * (-b).toNat) =
    (c + a * b).toNat
  rw [← Int.toNat_sub]
  congr 1
  push_cast
  have hc : (c.toNat : ℤ) - (-c).toNat = c := by omega
  have hb : (b.toNat : ℤ) - (-b).toNat = b := by omega
  calc
    _ = ((c.toNat : ℤ) - (-c).toNat) + (a : ℤ) * ((b.toNat : ℤ) - (-b).toNat) := by ring
    _ = _ := by rw [hc,hb]

private theorem pack_pr (n : ℕ) (f : ℕ → ℕ → ℕ)
    (h : ∀ i < n, Primrec fun a => f a i) :
    Primrec fun a => Coding.pack n (f a) := by
  induction n generalizing f with
  | zero => exact Primrec.const _
  | succ n ih =>
    exact Primrec₂.natPair.comp (h 0 (by omega))
      (ih (fun a j => f a (j+1)) fun j hj => h (j+1) (by omega))

private theorem matrix_pr (A : ℕ → Fin r → Vec d)
    (h : ∀ i j, Affine fun a => A a i j) :
    Primrec fun a => Coding.matrixCode (A a) := by
  unfold Coding.matrixCode
  apply pack_pr
  intro i hi
  simp only [dif_pos hi,Coding.vecCode]
  apply pack_pr
  intro j hj
  simp only [dif_pos hj]
  have entry := h ⟨i,hi⟩ ⟨j,hj⟩
  exact Primrec₂.natPair.comp entry.toNat_pr entry.neg.toNat_pr

theorem graph_pr (G : Graph v m d k) (g : ℕ → Fin m → Vec d)
    (h : ∀ e i, Affine fun a => g a e i) :
    Primrec fun a => ({ G with offset := g a }).toRows.toInput := by
  have ha : Primrec fun a => Coding.matrixCode ({ G with offset := g a }).toRows.A :=
    matrix_pr _ fun i j => lhs_affine G g h (Rows.unitVec j, 0) i
  have hb : Primrec fun a => Coding.matrixCode ({ G with offset := g a }).toRows.B :=
    matrix_pr _ fun i j => lhs_affine G g h (0, Rows.unitVec j) i
  have hr : Primrec fun a => Coding.vecCode ({ G with offset := g a }).toRows.rhs :=
    Primrec.const (Coding.vecCode G.toRows.rhs)
  exact (Primrec.const _).pair ((Primrec.const _).pair (ha.pair (hb.pair hr)))

/-- Fixed control and affine offsets give a primitive recursive family of
integer inputs, including the two budgets and all selector inequalities. -/
theorem input_pr (σ : V ≃ Fin n) (f : ℕ → V → Bool → V × Offset) (p q : V)
    (hdst : ∀ v b a, (f a v b).1 = (f 0 v b).1)
    (hoff : ∀ v b i a, Numbering.offset (f a v b).2 i =
      Numbering.offset (f 0 v b).2 i + (a : ℤ) *
        (Numbering.offset (f 1 v b).2 i - Numbering.offset (f 0 v b).2 i)) :
    Primrec fun a => (Numbering.rows σ (f a) p q).toInput := by
  let G := fun a => BudgetRows.funded (Numbering.graph σ (f a)) (σ p) (σ q) Numbering.weight
  have dst (a : ℕ) : (G a).dst = (G 0).dst := by
    funext e
    exact congrArg σ (hdst _ _ a)
  have eq (a : ℕ) : G a = { G 0 with offset := (G a).offset } := by
    change Graph.mk (G 0).src (G a).dst (G 0).L (G a).offset (G 0).A (G 0).b = _
    rw [dst a]
  have h : ∀ e i, Affine fun a => (G a).offset e i := by
    intro e i
    cases i using Fin.addCases with
    | left i =>
      simp only [G,BudgetRows.funded,Fin.append_left]
      exact hoff _ _ i
    | right i =>
      simp only [G,BudgetRows.funded,Fin.append_right]
      exact fixed (fun _ => rfl)
  apply (graph_pr (G 0) (fun a => (G a).offset) h).of_eq
  intro a
  change _ = (G a).toRows.toInput
  exact congrArg (fun g => Graph.toRows g |>.toInput) (eq a).symm

end SLC.AffineRows
