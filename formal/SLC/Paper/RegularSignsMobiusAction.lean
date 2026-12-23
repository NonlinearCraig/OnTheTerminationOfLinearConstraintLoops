import SLC.Paper.RegularSignsAverage

/-!
# Inverting the denominator on a finite rate block

Choose a polynomial g inverse to η + β X modulo (X - μ)^m. On that
block ψ x at n is obtained by applying (X g)^n to x and evaluating
at time zero. All coordinates at a fixed rate use the same g.
-/

open Polynomial

namespace SLC.RegularSigns.Shift.Mobius
open Finset
noncomputable section

variable {η β μ : ℝ} {g : ℝ[X]} {m : ℕ} {x : Seq}

def den (η β : ℝ) : ℝ[X] := C η + C β * X

def rate (η β μ : ℝ) := μ / (η + β * μ)

def Killed (μ : ℝ) (m : ℕ) (x : Seq) : Prop := act ((X-C μ)^m) x = 0

def Inverse (η β μ : ℝ) (m : ℕ) (g : ℝ[X]) :=
  ∀ x : Seq, Killed μ m x → act (den η β * g) x = x

theorem Killed.mono {n : ℕ} (h : Killed μ m x) (le : m ≤ n) : Killed μ n x := by
  unfold Killed at *
  rw [← Nat.sub_add_cancel le,pow_add,act_mul,h,map_zero]

theorem Killed.image (h : Killed μ m x) (p : ℝ[X]) : Killed μ m (act p x) := by
  unfold Killed at *
  rw [commute,h,map_zero]

theorem inverse (he : 0 < η) (hb : 0 < β) (hp : 0 < μ) (m : ℕ) :
    ∃ g, Inverse η β μ m g := by
  let c := η + β * μ
  have hc : 0 < c := add_pos he (mul_pos hb hp)
  have inv : C c * C c⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ hc.ne',map_one]
  have eq : den η β = C c + C β * (X-C μ) := by
    unfold den c
    rw [map_add,map_mul]
    ring
  have residual (k : ℕ) : ∃ g h : ℝ[X], 1 - den η β * g = (X-C μ)^k * h := by
    induction k with
    | zero => exact ⟨0,1,by simp⟩
    | succ k ih =>
      obtain ⟨g,h,hg⟩ := ih
      refine ⟨g+C c⁻¹ * (X-C μ)^k * h,-(C β * C c⁻¹ * h),?_⟩
      rw [mul_add,← sub_sub,hg,eq,pow_succ]
      have one : C c * (C c⁻¹ * (X-C μ)^k * h) = (X-C μ)^k * h := by
        rw [← mul_assoc,← mul_assoc,inv,one_mul]
      rw [add_mul,one]
      ring
  obtain ⟨g,h,hg⟩ := residual m
  refine ⟨g,fun x hx => ?_⟩
  have zero := congrArg (fun p => act p x) hg
  change act (1-den η β*g) x = act ((X-C μ)^m * h) x at zero
  rw [act_sub,act_one,act_mul _ h,commute _ h,show act ((X-C μ)^m) x = 0 from hx,map_zero] at zero
  exact (sub_eq_zero.mp zero).symm

def psi (g : ℝ[X]) : Module.End ℝ Seq where
  toFun x n := act ((X*g)^n) x 0
  map_add' x y := by funext n; simp only [map_add,Pi.add_apply]
  map_smul' a x := by funext n; simp only [map_smul,Pi.smul_apply,RingHom.id_apply]

theorem psi_zero (g : ℝ[X]) (x : Seq) : psi g x 0 = x 0 := by
  change act ((X*g)^0) x 0 = _
  rw [pow_zero,act_one]

theorem psi_shift (g : ℝ[X]) (x : Seq) (i : ℕ) :
    act (X^i) (psi g x) = psi g (act ((X*g)^i) x) := by
  funext n
  rw [act_shift]
  change act ((X*g)^(n+i)) x 0 = act ((X*g)^n) (act ((X*g)^i) x) 0
  rw [pow_add,act_mul]

theorem rate_pos (he : 0 < η) (hb : 0 < β) (hp : 0 < μ) : 0 < rate η β μ :=
  div_pos hp (add_pos he (mul_pos hb hp))

theorem rate_gap (he : 0 < η) (hb : 0 < β) (hp : 0 < μ) : 0 < 1 - β * rate η β μ := by
  unfold rate
  rw [sub_pos,← mul_div_assoc,div_lt_iff₀ (add_pos he (mul_pos hb hp)),one_mul]
  exact lt_add_of_pos_left _ he

theorem psi_diff (he : 0 < η) (hb : 0 < β) (hp : 0 < μ) (inv : Inverse η β μ m g)
    (h : Killed μ m x) :
    diff (rate η β μ) (psi g x) =
      (1 - β * rate η β μ) • psi g (act g (diff μ x)) := by
  let a := rate η β μ
  have eq : a * (η + β*μ) = μ := div_mul_cancel₀ μ (add_pos he (mul_pos hb hp)).ne'
  have const : (1-β*a) * μ = a*η := by linarith only [eq]
  have id : X*g - C a * (den η β*g) = C (1-β*a) * (g * (X-C μ)) := by
    have e := congrArg C const
    simp only [map_mul] at e
    unfold den
    calc
      _ = C (1-β*a) * (g*X) - (C a * C η)*g := by rw [map_sub,map_one,map_mul]; ring
      _ = _ := by rw [← e]; ring
  have shift : act X (psi g x) = psi g (act (X*g) x) := by
    simpa only [pow_one] using psi_shift g x 1
  rw [← act_diff,act_sub,shift,act_const,← act_diff]
  change psi g (act (X*g) x) - a • psi g x =
    (1-β*a) • psi g (act g (act (X-C μ) x))
  have factor : act (C a * (den η β*g)) x = a • x := by rw [act_mul,inv x h,act_const]
  rw [← map_smul,← factor,← map_sub,← act_sub,id,act_mul,act_const,map_smul,act_mul]

end
end SLC.RegularSigns.Shift.Mobius
