import SLC.Source
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.Basic

/-! # Primitive recursive rational encodings of a unary input -/

namespace SLC.Restarts

/-- A suffix consisting of `k` copies of `c`, followed by `d`. -/
def tail (B c d : ℕ) : ℕ → ℚ
  | 0 => d / (B : ℚ)
  | k+1 => (c + tail B c d k) / B

/-- The base-`B` pure fraction with digit `a` on empty input and digits
`b, c, ..., c, d` on a nonempty input. -/
def Horner (B a b c d : ℕ) : ℕ → ℚ
  | 0 => a / (B : ℚ)
  | k+1 => (b + tail B c d k) / B

private def prepend (B u : ℕ) (q : ℕ × ℕ) : ℕ × ℕ :=
  (u * q.2 + q.1, q.2 * B)

private theorem prepend_pr (B u : ℕ) : Primrec (prepend B u) :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const u) Primrec.snd)
    Primrec.fst).pair (Primrec.nat_mul.comp Primrec.snd (Primrec.const B))

private theorem prepend_eq {B : ℕ} (hb : 0 < B) (u : ℕ) (q : ℕ × ℕ) (hq : 0 < q.2) :
    0 < (prepend B u q).2 ∧
      ((prepend B u q).1 : ℚ) / (prepend B u q).2 = (u + (q.1 : ℚ) / q.2) / B := by
  refine ⟨Nat.mul_pos hq hb, ?_⟩
  have nz : (q.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  simp only [prepend, Nat.cast_add, Nat.cast_mul]
  rw [div_mul_eq_div_div, add_div, mul_div_cancel_right₀ _ nz]

/-- Primitive recursion computes a numerator and strictly positive
denominator directly, without reducing the fraction to lowest terms. -/
theorem horner_pr (B a b c d : ℕ) (hb : 0 < B) :
    ∃ f g : ℕ → ℕ, Primrec f ∧ Primrec g ∧
      ∀ p, 0 < g p ∧ Horner B a b c d p = (f p : ℚ) / g p := by
  let t : ℕ → ℕ × ℕ := Nat.rec (d, B) (fun _ q => prepend B c q)
  have ht : Primrec t :=
    Primrec.nat_rec₁ (d, B) ((prepend_pr B c).comp₂ Primrec₂.right)
  have good (k : ℕ) : 0 < (t k).2 ∧ tail B c d k = ((t k).1 : ℚ) / (t k).2 := by
    induction k with
    | zero => exact ⟨hb, rfl⟩
    | succ k ih =>
      obtain ⟨pos, eq⟩ := prepend_eq hb c (t k) ih.1
      refine ⟨pos, ?_⟩
      rw [tail, ih.2]
      exact eq.symm
  let v (p : ℕ) : ℕ × ℕ := p.casesOn (a, B) (fun k => prepend B b (t k))
  have hv : Primrec v := Primrec.nat_casesOn₁ (a, B) ((prepend_pr B b).comp ht)
  refine ⟨fun p => (v p).1, fun p => (v p).2, Primrec.fst.comp hv, Primrec.snd.comp hv, ?_⟩
  intro p
  cases p with
  | zero => exact ⟨hb, rfl⟩
  | succ k =>
    obtain ⟨pos, eq⟩ := prepend_eq hb b (t k) (good k).1
    refine ⟨pos, ?_⟩
    rw [Horner, (good k).2]
    exact eq.symm

end SLC.Restarts
