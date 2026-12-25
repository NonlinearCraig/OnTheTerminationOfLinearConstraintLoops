import SLC.Concise.PeriodShift
import SLC.Paper.RegularSignsLeading
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Positivity

/-!
# Growth estimates used for the common integer shift

A Jordan term is normalized with r^t instead of r^(t-k).
The coefficient sequence may oscillate, subject only to a uniform bound.
This permits other frequencies of the same modulus as the growing real
term in the old trajectory and in the rounding errors.
-/

namespace SLC.PeriodShift
open Finset RegularSigns

variable {r q : ℝ} {d k : ℕ} {f g c : ℕ → ℝ}

def wave (r : ℝ) (d : ℕ) (c : ℕ → ℝ) (t : ℕ) : ℝ :=
  r^t * (t.choose d : ℝ) * c t

private theorem choose_upper (t k : ℕ) : (t.choose k : ℝ) ≤ (t : ℝ)^k := by
  have h : t.choose k ≤ t^k := calc
    _ ≤ k.factorial * t.choose k := Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
    _ = t.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose t k).symm
    _ ≤ _ := Nat.descFactorial_le_pow _ _
  exact_mod_cast h

private theorem choose_lower (t k : ℕ) (big : 2*k ≤ t) :
    (t : ℝ)^k ≤ (2^k * (k.factorial : ℝ)) * (t.choose k : ℝ) := by
  have h : t^k ≤ (2^k * k.factorial) * t.choose k := calc
    _ ≤ (2*(t+1-k))^k := Nat.pow_le_pow_left (by omega) k
    _ = 2^k * (t+1-k)^k := mul_pow _ _ _
    _ ≤ 2^k * t.descFactorial k :=
      Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)
    _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose,mul_assoc]
  exact_mod_cast h

theorem wave_bound (hq : 0 < q) (k : ℕ) {C : ℝ} (hc : ∀ t, |c t| ≤ C) (t : ℕ) :
    |wave q k c t| ≤ C * monomial q k t := by
  rw [wave,abs_mul,abs_of_nonneg (by positivity : 0 ≤ q^t * (t.choose k : ℝ)),mul_comm]
  exact mul_le_mul (hc _) (mul_le_mul_of_nonneg_left (choose_upper t k) (by positivity))
    (by positivity) ((abs_nonneg _).trans (hc t))

theorem wave_minor (hq : 0 < q) (ord : Earlier q k r d) {C : ℝ} (hc : ∀ t, |c t| ≤ C) :
    Minor r d (wave q k c) :=
  Minor.of_bound hq ord C 0 (fun t _ => wave_bound hq k hc t)

theorem wave_positive (hr : 0 < r) (d : ℕ) {a : ℝ} (ha : 0 < a) :
    Margin r d (wave r d (fun _ => a)) := by
  let D : ℝ := 2^d * d.factorial
  have hD : 0 < D := mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  refine ⟨a / D,div_pos ha hD,2*d,fun t ht => ?_⟩
  have b : (t : ℝ)^d ≤ D * t.choose d := choose_lower t d ht
  calc
    a / D * monomial r d t ≤ a / D * (r^t * (D * t.choose d)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (pow_nonneg hr.le _))
        (div_pos ha hD).le
    _ = wave r d (fun _ => a) t := by
      rw [show a / D * (r^t * (D * t.choose d)) =
        a / D * D * (r^t * t.choose d) by ring,div_mul_cancel₀ _ hD.ne',mul_comm]
      rfl

/-- An upper spectral support condition, with a separate case for
subleading contributions such as polynomially bounded forcing. -/
inductive Supported (r : ℝ) (d : ℕ) : (ℕ → ℝ) → Prop
  | lower {f : ℕ → ℝ} (h : Minor r d f) : Supported r d f
  | same {c : ℕ → ℝ} (C : ℝ) (hc : ∀ t, |c t| ≤ C) : Supported r d (wave r d c)
  | add {f g : ℕ → ℝ} : Supported r d f → Supported r d g → Supported r d (fun n => f n + g n)

theorem Supported.term (hq : 0 < q)
    (ord : Earlier q k r d ∨ (q = r ∧ k = d)) {C : ℝ} (hc : ∀ t, |c t| ≤ C) :
    Supported r d (wave q k c) := by
  rcases ord with e|⟨rfl,rfl⟩
  · exact .lower (wave_minor hq e hc)
  · exact .same _ hc

theorem Supported.polynomial (hr : 1 < r) (d k : ℕ) {C : ℝ} (N : ℕ)
    (hc : ∀ t ≥ N, |f t| ≤ C * (t : ℝ)^k) : Supported r d f :=
  .lower (Minor.of_bound (r := 1) (k := k) zero_lt_one (.inl hr) C N
    (fun t ht => by simpa [monomial] using hc t ht))

theorem Supported.sum {B : Type} (hr : 0 < r) (s : Finset B) (u : B → ℕ → ℝ)
    (h : ∀ i ∈ s, Supported r d (u i)) : Supported r d (fun n => ∑ i ∈ s, u i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Supported.lower (Minor.zero hr d)
  | @insert i s ne ih =>
    simp only [sum_insert ne]
    exact .add (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Supported.bound (hr : 0 < r) (h : Supported r d f) :
    Bounded (monomial r d) f := by
  induction h with
  | lower sm => exact ⟨1,sm _ zero_lt_one⟩
  | same C hc => exact ⟨C,0,fun t _ => wave_bound hr d hc t⟩
  | @add f g _ _ hf hg =>
    obtain ⟨A,M,a⟩ := hf
    obtain ⟨B,N,b⟩ := hg
    refine ⟨A+B,max M N,fun t ht => ?_⟩
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (a t (by omega)) (b t (by omega)))

/-- A single positive real leading term wins over all lower pairs. -/
theorem sum_positive {B : Type} (hr : 0 < r) (s : Finset B) (u : B → ℕ → ℝ)
    {i : B} (hi : i ∈ s) (lead : Margin r d (u i))
    (others : ∀ j ∈ s, j ≠ i → Minor r d (u j)) :
    Margin r d (fun t => ∑ j ∈ s, u j t) := by
  classical
  have sm := Minor.sum hr (s.erase i) u
    (fun j hj => others j (mem_of_mem_erase hj) (mem_erase.mp hj).1)
  have eq : (fun t => ∑ j ∈ s, u j t) =
      fun t => u i t + ∑ j ∈ s.erase i, u j t :=
    funext fun _ => (add_sum_erase _ _ hi).symm
  rw [eq]
  exact lead.add_minor sm

end SLC.PeriodShift
