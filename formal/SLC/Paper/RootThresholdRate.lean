import SLC.Paper.RootThresholdPell
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order

/-!
# An explicit integer precision for signed square roots

For a block of b iterations the residual ratio is at most one half.
Bernoulli's inequality suffices, avoiding analytic error constants.
The clock length uses the least integer h satisfying 8u ≤ 2^h.
-/

namespace SLC.RootThreshold
open Finset
noncomputable section

structure Input (m : ℕ) where
  a : Fin m → ℕ
  sign : Fin m → Bool
  pos : ∀ i, 1 ≤ a i
  many : 1 ≤ m

theorem half_ratio {b : ℕ} {r : ℝ} (hr : 1 ≤ r) (hb : r < b) :
    rho (b : ℝ) r ^ b ≤ 2⁻¹ := by
  have rp := zero_lt_one.trans_le hr
  have bp := rp.trans hb
  have br := add_pos bp rp
  let x := 1 + (b : ℝ)⁻¹
  have xp : 0 < x := by unfold x; positivity
  have two : 2 ≤ x^b := by
    have bern (n : ℕ) : 1 + (n : ℝ) * (b : ℝ)⁻¹ ≤ x^n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ,Nat.cast_succ]
        apply le_trans _ (mul_le_mul_of_nonneg_right ih xp.le)
        unfold x
        nlinarith [show 0 ≤ (n : ℝ) * ((b : ℝ)⁻¹)^2 by positivity]
    have h := bern b
    rw [mul_inv_cancel₀ bp.ne'] at h
    linarith
  have pos : 0 ≤ rho (b : ℝ) r := div_nonneg (sub_nonneg.mpr hb.le) br.le
  have bound : rho (b : ℝ) r * x ≤ 1 := by
    unfold rho x
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hr bp.le]
  rw [← one_div,le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  apply (mul_le_mul_of_nonneg_left two (pow_nonneg pos b)).trans
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg pos xp.le) bound

namespace Input
variable {m : ℕ} (P : Input m)

def b := (univ.sup P.a) + 2
def u := m * P.b

theorem a_lt (i) : P.a i < P.b :=
  lt_of_le_of_lt (le_sup (f := P.a) (mem_univ i)) (by unfold b; omega)

theorem b_pos : 1 ≤ P.b := by unfold b; omega
theorem u_pos : 1 ≤ P.u := Nat.mul_pos P.many P.b_pos

private theorem log_exists : ∃ h : ℕ, 8*P.u ≤ 2^h := by
  have two (n : ℕ) : n+1 ≤ 2^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; omega
  exact ⟨8*P.u,(Nat.le_succ _).trans (two _)⟩

def bits : ℕ := Nat.find P.log_exists
def blocks : ℕ := P.bits * (2^m+2)
def k : ℕ := P.b * P.blocks

theorem bits_spec : 8*P.u ≤ 2^P.bits := Nat.find_spec P.log_exists

theorem k_pos : 1 ≤ P.k := by
  have p : P.bits ≠ 0 := by
    intro bad
    have lim := P.bits_spec
    rw [bad,pow_zero] at lim
    have := P.u_pos
    omega
  exact Nat.mul_pos P.b_pos (Nat.mul_pos (Nat.pos_of_ne_zero p) (by positivity))

def root (i : Fin m) := Real.sqrt (P.a i)
def total := ∑ i, value (P.sign i) (P.root i)

theorem root_one (i : Fin m) : 1 ≤ P.root i := by
  have h : (1 : ℝ) ≤ P.a i := by exact_mod_cast P.pos i
  simpa only [root,Real.sqrt_one] using Real.sqrt_le_sqrt h

theorem root_sq (i : Fin m) : P.root i * P.root i = P.a i :=
  Real.mul_self_sqrt (Nat.cast_nonneg _)

theorem root_lt (i : Fin m) : P.root i < P.b := by
  have r := P.root_one i
  have ra := le_mul_of_one_le_right (zero_le_one.trans r) r
  rw [P.root_sq] at ra
  exact ra.trans_lt (Nat.cast_lt.mpr (P.a_lt i))

def choice (K : Type) [Field K] (i : Fin m) :=
  approx (P.a i : K) (P.b : K) P.k (P.sign i)

def estimate (K : Type) [Field K] := ∑ i, value (P.sign i) (P.choice K i)

def precision : ℝ := 2^P.blocks

theorem decay (i : Fin m) :
    rho (P.b : ℝ) (P.root i) ^ P.k ≤ P.precision⁻¹ := by
  rw [k,pow_mul,precision,← inv_pow]
  have pos : 0 ≤ rho (P.b : ℝ) (P.root i) := by
    have lo := P.root_one i
    have hi := P.root_lt i
    exact div_nonneg (sub_nonneg.mpr hi.le) (by linarith)
  exact pow_le_pow_left₀ (pow_nonneg pos _)
    (half_ratio (P.root_one i) (P.root_lt i)) _

theorem estimate_error :
    0 ≤ P.total - P.estimate ℝ ∧
    P.total - P.estimate ℝ ≤ 2 * P.u * P.precision⁻¹ := by
  have err (i : Fin m) := approx_error (P.root_one i) (P.root_sq i)
    (Nat.cast_lt.mpr (P.a_lt i)) P.k_pos (P.sign i)
  rw [total,estimate,← sum_sub_distrib]
  refine ⟨sum_nonneg fun i _ => (err i).1,?_⟩
  calc
    _ ≤ ∑ _i : Fin m, 2 * (P.b : ℝ) * P.precision⁻¹ :=
      sum_le_sum fun i _ => (err i).2.trans (mul_le_mul_of_nonneg_left
        (P.decay i) (by positivity))
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,u,Nat.cast_mul]; ring

theorem precision_strict :
    (2*(P.u : ℝ)+1) * (P.u : ℝ)^(2^m-1) < P.precision := by
  have lo : (1 : ℝ) ≤ P.u := by exact_mod_cast P.u_pos
  have hi : 8*(P.u : ℝ) ≤ 2^P.bits := by exact_mod_cast P.bits_spec
  have pos : 0 < (P.u : ℝ) := zero_lt_one.trans_le lo
  rw [precision,blocks,pow_mul]
  calc
    _ < (8*(P.u : ℝ)) * (P.u : ℝ)^(2^m-1) :=
      mul_lt_mul_of_pos_right (by linarith) (pow_pos pos _)
    _ ≤ (8*(P.u : ℝ)) * ((2 : ℝ)^P.bits)^(2^m-1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos.le (by linarith) _) (by positivity)
    _ ≤ (2 : ℝ)^P.bits * ((2 : ℝ)^P.bits)^(2^m-1) :=
      mul_le_mul_of_nonneg_right hi (by positivity)
    _ ≤ _ := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num))
        ((Nat.succ_le_succ (Nat.sub_le (2^m) 1)).trans (Nat.le_succ _))

theorem tiny : ((2 : ℝ)⁻¹)^P.k ≤ P.precision⁻¹ := by
  rw [inv_pow,precision]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left _ P.b_pos))

theorem strict_of_bound (pos : 0 < P.total)
    (bound : 1 ≤ |P.total| * (P.u : ℝ)^(2^m-1)) :
    ((2 : ℝ)⁻¹)^P.k < P.estimate ℝ := by
  rw [abs_of_pos pos] at bound
  have hp : 0 < P.precision := by unfold precision; positivity
  have up : 0 < (P.u : ℝ) := Nat.cast_pos.mpr P.u_pos
  have aux : (2*(P.u : ℝ)+1) * P.precision⁻¹ < P.total := by
    apply lt_of_mul_lt_mul_right _ (pow_pos up (2^m-1)).le
    apply lt_of_lt_of_le _ bound
    rw [mul_right_comm,← div_eq_mul_inv,div_lt_one hp]
    exact P.precision_strict
  linarith [P.tiny,P.estimate_error.2]

end Input
end
end SLC.RootThreshold
