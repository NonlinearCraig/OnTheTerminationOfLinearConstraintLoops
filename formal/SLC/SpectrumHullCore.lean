import SLC.Rows
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite convex combinations of integer transitions

A leaf is the simultaneous embedding of two endpoints of one integer
edge. At an internal node the *same* two weights are applied to the
sources and to the targets. No closure by limits is used.
-/

namespace SLC.Spectrum

variable {d : ℕ}

def embed (F : Type) [Field F] (x : Vec d) : Fin d → F := fun i => (x i : F)

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

inductive Hull (R : Vec d → Vec d → Prop) : (Fin d → F) → (Fin d → F) → Prop
  | basic {x y : Vec d} (h : R x y) : Hull R (embed F x) (embed F y)
  | mix {x y z w : Fin d → F} (hx : Hull R x y) (hz : Hull R z w)
      {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
      Hull R (a • x + b • z) (a • y + b • w)

theorem Hull.segment {R : Vec d → Vec d → Prop} {l x u : F}
    (hl : l ≤ x) (hu : x ≤ u) (f g : F → Fin d → F)
    (hf : ∀ a, f (a*l+(1-a)*u) = a • f l + (1-a) • f u)
    (hg : ∀ a, g (a*l+(1-a)*u) = a • g l + (1-a) • g u)
    (h₁ : Hull R (f l) (g l)) (h₂ : Hull R (f u) (g u)) :
    Hull R (f x) (g x) := by
  rcases (hl.trans hu).eq_or_lt with he | lt
  · have hx : l = x := le_antisymm hl (hu.trans he.ge)
    exact hx ▸ h₁
  let a := (u-x)/(u-l)
  have pos := sub_pos.mpr lt
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hu) pos.le
  have hb : 0 ≤ 1-a := sub_nonneg.mpr ((div_le_iff₀ pos).mpr (by linarith))
  have av : a*l + (1-a)*u = x := by
    have e : a * (u-l) = u-x := div_mul_cancel₀ _ pos.ne'
    linarith only [e]
  rw [← av,hf,hg]
  exact h₁.mix h₂ ha hb (by ring)

end SLC.Spectrum
