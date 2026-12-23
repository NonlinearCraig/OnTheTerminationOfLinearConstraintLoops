import SLC.SpectrumRays
import SLC.SpectrumCore
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The lower bound on depth in Theorem 37

For a finite timer of length t the displacement with zero timer change
is witnessed by two integer edges. Their slack coordinates are zero
and one. The same displacement inequalities then hold at the weighted
mean with slack 1/(t+1).
-/
namespace SLC.Spectrum
open Ranking

variable (M : ℕ) (t : Option ℕ)

private def E (x w : Vec 4) : Prop :=
  guard M t x ∧ w 0 = x 0 - x 1 ∧ w 1 = x 1 ∧ w 2 = 0 ∧ w 3 = tick t x - x 3

private theorem link (x w : Vec 4) (e : E M t x w) : Step M t x (x+w) := by
  obtain ⟨g,a,b,c,d⟩ := e
  refine ⟨g,?_⟩
  funext j
  fin_cases j <;> simp [update,a,b,c,d] <;> ring

private def v (j : ℕ) : Vec 4 := ![(M:ℤ) - j,1,0,0]

private def delta : Vec 4 := ![1,0,0,if t.isSome then 1 else 0]

private def base (b : Bool) : Vec 4 := ![M + (if b then K t else 0),1,if b then 1 else 0,0]

private def change (b : Bool) : Vec 4 :=
  if b then v M 0 + (t.getD 0) • delta t else v M 0 - delta t

private theorem anchor (ok : ∀ j, t = some j → 1 ≤ j) (b : Bool) :
    E M t (base M t b) (change M t b) := by
  cases t with
  | none => cases b <;> simp [E,guard,timerGuard,base,change,v,delta,tick,K]; omega
  | some n =>
    have nt := ok n rfl
    have nonneg : 0 ≤ ((n:ℤ)-1)*((n:ℤ)+1) :=
      mul_nonneg (by omega) (by omega)
    cases b <;> simp [E,guard,timerGuard,base,change,v,delta,tick,K,nonneg]; omega

private theorem closed (x w : Vec 4) (h : E M t x w) (j : ℕ) (hj : j < M+1) (m : ℕ) :
    E M t (x + m • v M j) (w + m • v M (j+1)) := by
  obtain ⟨⟨y,s,x₀,top,u⟩,a,b,c,d⟩ := h
  have inc : 0 ≤ (m:ℤ) * (M - (j:ℤ)) := mul_nonneg (by omega) (by omega)
  have dec : (m:ℤ) * (M - (j:ℤ)) ≤ (m:ℤ) * M :=
    mul_le_mul_of_nonneg_left (by omega) (by omega)
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · simp [v]; omega
  · simpa [v] using s
  · simpa [v] using add_nonneg x₀ inc
  · simp [v]; linarith only [top,dec]
  · cases t with
    | none => trivial
    | some n => simpa [v,timerGuard] using u
  · simp [v,a]; ring
  · simp [v,b]
  · simp [v,c]
  · cases t <;> simp [v,d,tick]

private def fan (ok : ∀ j, t = some j → 1 ≤ j) : Rays (E M t) (M+1) where
  x := base M t
  w := change M t
  v := v M
  base := anchor M t ok
  shift := closed M t
  mean := by
    intro L c h
    have a := h false
    have b := h true
    simp only [change,Bool.false_eq_true,if_false,if_true,map_sub,map_add,map_nsmul] at a b
    rw [nsmul_eq_mul] at b
    rcases le_total (L (delta t)) 0 with le|ge
    · linarith only [le,a]
    · exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) ge)).trans b

theorem lower (ok : ∀ j, t = some j → 1 ≤ j) {k : ℕ}
    {f : Fin (k+1) → Affine 4} (rank : Multiphase (Step M t) fun i => (f i).eval) :
    M+2 ≤ k+1 := by
  by_contra! ne
  exact (fan M t ok).lower (by omega : k+1 ≤ M+1) (link M t) rank

end SLC.Spectrum
