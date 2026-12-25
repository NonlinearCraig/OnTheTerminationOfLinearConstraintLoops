import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The Subset Sum transition relation of §4 in `field-termination.tex`.

We use indices starting at zero, so the first weight is 8. Only entries
`i < n` and `j < i < n` of the arrays are used. The proof works for every
dimension, including zero. Rounding each normalized coordinate at 1/2 gives
an explicit path length bound in place of compactness.
-/

namespace SLC.Fields
open Finset

structure Instance where
  n : ℕ
  a : ℕ → ℕ
  target : ℕ

def Solvable (I : Instance) : Prop :=
  ∃ b : ℕ → ℕ, (∀ i < I.n, b i = 0 ∨ b i = 1) ∧
    ∑ i ∈ range I.n, I.a i * b i = I.target

def weight (i : ℕ) : ℕ := 8 ^ (i + 1)
def width (n : ℕ) : ℕ := ∑ i ∈ range n, weight i
def mass (I : Instance) : ℕ := ∑ i ∈ range I.n, I.a i

theorem weight_sum (i : ℕ) : 7 * width i + 8 = weight i := by
  induction i with
  | zero => simp [weight, width]
  | succ i ih =>
    have hw : weight (i + 1) = weight i * 8 := by
      unfold weight
      rw [pow_succ 8 (i + 1)]
    unfold width at *
    rw [sum_range_succ, hw]
    omega

structure State (K : Type) where
  h : K
  u : ℕ → K
  v : ℕ → ℕ → K
  q : K

section Ring
variable {K : Type} [CommRing K]

def score (n : ℕ) (p : ℕ → K) : K :=
  ∑ i ∈ range n, (weight i : K) * p i

def diag (n : ℕ) (p : ℕ → K) : K :=
  ∑ i ∈ range n, (weight i : K) ^ 2 * p i

def mixed (n : ℕ) (s : ℕ → ℕ → K) : K :=
  ∑ i ∈ range n, ∑ j ∈ range i, (weight i : K) * weight j * s i j

def variance (n : ℕ) (p : ℕ → K) : K :=
  diag n (fun i => p i * (1 - p i))

private lemma score_sq (n : ℕ) (p : ℕ → K) :
    (score n p) ^ 2 =
    diag n (fun i => p i ^ 2) + 2 * mixed n (fun i j => p i * p j) := by
  induction n with
  | zero => simp [score, diag, mixed]
  | succ n ih =>
    have cross : (∑ j ∈ range n, (weight n : K) * weight j * (p n * p j)) =
        weight n * p n * score n p := by
      rw [score, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    unfold score diag mixed
    rw [sum_range_succ, sum_range_succ, sum_range_succ, cross]
    unfold score diag mixed at ih
    unfold score
    rw [add_sq, ih]
    ring

private lemma score_scale (n : ℕ) (c : K) (p : ℕ → K) :
    score n (fun i => c * p i) = c * score n p := by
  unfold score
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma diag_scale (n : ℕ) (c : K) (p : ℕ → K) :
    diag n (fun i => c * p i) = c * diag n p := by
  unfold diag
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma mixed_scale (n : ℕ) (c : K) (s : ℕ → ℕ → K) :
    mixed n (fun i j => c * s i j) = c * mixed n s := by
  unfold mixed
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

end Ring

section Construction
variable {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The homogeneous constraints at either endpoint. -/
structure Cone (I : Instance) (X : State K) : Prop where
  h_nonneg : 0 ≤ X.h
  u_range : ∀ i < I.n, 0 ≤ X.u i ∧ X.u i ≤ X.h
  v_range : ∀ i < I.n, ∀ j < i, 0 ≤ X.v i j ∧ X.v i j ≤ X.u i ∧
    X.v i j ≤ X.u j ∧ X.u i + X.u j - X.h ≤ X.v i j
  score_eq : X.q = score I.n X.u
  balance : ∑ i ∈ range I.n, (I.a i : K) * X.u i = I.target * X.h

/-- The homogeneous transition relation H before imposing a lower bound on h. -/
structure ConeEdge (I : Instance) (X Y : State K) : Prop where
  src : Cone I X
  dst : Cone I Y
  height : Y.h = X.h + X.q
  step : Y.q = X.q + diag I.n X.u + 2 * mixed I.n X.v

/-- The relation R, including the source guard. -/
structure Edge (I : Instance) (X Y : State K) : Prop where
  src : Cone I X
  dst : Cone I Y
  guard : 1 ≤ X.h
  height : Y.h = X.h + X.q
  step : Y.q = X.q + diag I.n X.u + 2 * mixed I.n X.v

omit [IsStrictOrderedRing K] in
lemma Edge.cone {I : Instance} {X Y : State K} (h : Edge I X Y) : ConeEdge I X Y :=
  ⟨h.src, h.dst, h.height, h.step⟩

private def scaled (I : Instance) (b : ℕ → ℕ) (c : K) : State K :=
  ⟨c, fun i => c * b i, fun i j => c * ((b i : K) * b j),
    c * score I.n (fun i => (b i : K))⟩

private lemma scaled_cone {I : Instance} {b : ℕ → ℕ}
    (hb : ∀ i < I.n, b i = 0 ∨ b i = 1)
    (hs : ∑ i ∈ range I.n, I.a i * b i = I.target)
    {c : K} (hc : 0 ≤ c) : Cone I (scaled I b c) := by
  constructor
  · exact hc
  · intro i hi
    rcases hb i hi with h | h <;> simp [scaled, h, hc]
  · intro i hi j hj
    rcases hb i hi with h | h <;>
      rcases hb j (hj.trans hi) with h' | h' <;>
        simp [scaled, h, h', hc]
  · exact (score_scale _ c (fun i => (b i : K))).symm
  · calc
      _ = (∑ i ∈ range I.n, I.a i * b i : ℕ) * c := by
        simp only [scaled, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [hs]; rfl

/-- Proposition 12, positive case. The same construction works in the
integers, rationals and reals. -/
theorem yes_run (I : Instance) (hs : Solvable I) :
    ∃ X : ℕ → State K, ∀ t, Edge I (X t) (X (t + 1)) := by
  obtain ⟨b, hb, he⟩ := hs
  let p : ℕ → K := fun i => b i
  let g := 1 + score I.n p
  have hg : 1 ≤ g := by
    apply le_add_of_nonneg_right
    unfold score p
    exact Finset.sum_nonneg (fun i _ => by positivity)
  have hg' (t : ℕ) : 1 ≤ g ^ t := one_le_pow₀ hg
  have hd : diag I.n p = diag I.n (fun i => p i ^ 2) := by
    apply Finset.sum_congr rfl
    intro i hi
    rcases hb i (mem_range.mp hi) with h | h <;> simp [p, h]
  refine ⟨fun t => scaled I b (g ^ t), fun t =>
    ⟨scaled_cone hb he (zero_le_one.trans (hg' t)),
     scaled_cone hb he (zero_le_one.trans (hg' (t+1))), hg' t, ?_, ?_⟩⟩
  · change g ^ (t + 1) = g ^ t + g ^ t * score I.n p
    rw [pow_succ, show g = 1 + score I.n p from rfl]
    ring
  · change g ^ (t + 1) * score I.n p = g ^ t * score I.n p +
      diag I.n (fun i => g ^ t * p i) +
      2 * mixed I.n (fun i j => g ^ t * (p i * p j))
    rw [diag_scale I.n _ p, mixed_scale I.n _ (fun i j => p i * p j), hd, pow_succ]
    calc
      _ = g ^ t * score I.n p + g ^ t * (score I.n p) ^ 2 := by
        rw [show g = 1 + score I.n p from rfl]
        ring
      _ = _ := by rw [score_sq]; ring

end Construction

section Drift
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I : Instance} {X Y : State K}

def p (X : State K) (i : ℕ) : K := X.u i / X.h
def s (X : State K) (i j : ℕ) : K := X.v i j / X.h
def z (X : State K) : K := X.q / X.h

lemma p_range (hx : Cone I X) (hp : 0 < X.h) (i : ℕ) (hi : i < I.n) :
    0 ≤ p X i ∧ p X i ≤ 1 := by
  obtain ⟨hl, hu⟩ := hx.u_range i hi
  exact ⟨div_nonneg hl hp.le, (div_le_one hp).mpr hu⟩

omit [IsStrictOrderedRing K] in
lemma score_p (hx : Cone I X) : score I.n (p X) = z X := by
  unfold z
  rw [hx.score_eq]
  unfold p
  simp only [div_eq_mul_inv, mul_comm _ (X.h)⁻¹, score_scale]

lemma z_range (hx : Cone I X) (hp : 0 < X.h) :
    0 ≤ z X ∧ z X ≤ width I.n := by
  rw [← score_p hx]
  constructor
  · exact Finset.sum_nonneg fun i hi =>
      mul_nonneg (Nat.cast_nonneg _) (p_range hx hp i (mem_range.mp hi)).1
  · unfold width
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun i hi =>
      mul_le_of_le_one_right (Nat.cast_nonneg _) (p_range hx hp i (mem_range.mp hi)).2

private lemma cone_height_pos (h : ConeEdge I X Y) (hp : 0 < X.h) : 0 < Y.h := by
  have hq : 0 ≤ X.q := by
    rw [h.src.score_eq]
    exact Finset.sum_nonneg fun i hi =>
      mul_nonneg (Nat.cast_nonneg _) (h.src.u_range i (mem_range.mp hi)).1
  linarith [h.height]

private lemma height_pos (h : Edge I X Y) : 0 < Y.h :=
  cone_height_pos h.cone (lt_of_lt_of_le zero_lt_one h.guard)

private lemma pair_loss (hx : Cone I X) (hp : 0 < X.h) {i j : ℕ}
    (hi : i < I.n) (hj : j < i) :
    p X i * p X j - s X i j ≤ p X i * (1 - p X i) := by
  obtain ⟨hv, _, _, hl⟩ := hx.v_range i hi j hj
  obtain ⟨h0, h1⟩ := p_range hx hp i hi
  rcases le_total (p X j) (1 - p X i) with h | h
  · exact (sub_le_self _ (div_nonneg hv hp.le)).trans (mul_le_mul_of_nonneg_left h h0)
  · have h' : p X i + p X j - 1 ≤ s X i j := by
      unfold p s
      rw [← add_div, ← div_self hp.ne', ← sub_div]
      exact div_le_div_of_nonneg_right hl hp.le
    nlinarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr h1)]

/-- Controlling all off-diagonal losses uses the geometric weights. -/
private lemma mixed_loss (hx : Cone I X) (hp : 0 < X.h) :
    7 * (mixed I.n (fun i j => p X i * p X j) - mixed I.n (s X)) ≤
    variance I.n (p X) := by
  unfold mixed variance diag
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  let e := p X i * (1 - p X i)
  have hr := p_range hx hp i (mem_range.mp hi)
  have he : 0 ≤ e := mul_nonneg hr.1 (sub_nonneg.mpr hr.2)
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ range i, (weight j : K) * (7 * weight i * e) := by
      apply Finset.sum_le_sum
      intro j hj
      have h := pair_loss hx hp (mem_range.mp hi) (mem_range.mp hj)
      have hv := mul_le_mul_of_nonneg_left h
        (show 0 ≤ 7 * (weight i : K) * weight j by positivity)
      unfold e
      linarith only [hv]
    _ = (7 * (width i : K)) * (weight i * e) := by
      rw [← Finset.sum_mul, width, Nat.cast_sum]
      ring
    _ ≤ (weight i : K) * (weight i * e) := by
      have hw : 7 * (width i : K) ≤ weight i := by
        exact_mod_cast (show 7 * width i ≤ weight i by have := weight_sum i; omega)
      exact mul_le_mul_of_nonneg_right hw (mul_nonneg (Nat.cast_nonneg _) he)
    _ = _ := by unfold e; ring

private lemma drift_identity (h : ConeEdge I X Y) (hp : 0 < X.h) :
    (1 + z X) * (z Y - z X) =
      diag I.n (p X) + 2 * mixed I.n (s X) - (score I.n (p X)) ^ 2 := by
  have hy : 0 < X.h + X.q := h.height ▸ cone_height_pos h hp
  rw [score_p h.src]
  have hdiag : diag I.n (p X) = X.h⁻¹ * diag I.n X.u := by
    unfold p
    simp only [div_eq_mul_inv, mul_comm _ (X.h)⁻¹, diag_scale]
  have hmixed : mixed I.n (s X) = X.h⁻¹ * mixed I.n X.v := by
    unfold s
    simp only [div_eq_mul_inv, mul_comm _ (X.h)⁻¹, mixed_scale]
  unfold z
  rw [hdiag, hmixed, h.height, h.step]
  field_simp
  ring

private lemma drift_cross (h : ConeEdge I X Y) (hp : 0 < X.h) :
    5 * variance I.n (p X) ≤ 7 * (1 + z X) * (z Y - z X) := by
  have hv : variance I.n (p X) =
      diag I.n (p X) - diag I.n (fun i => p X i ^ 2) := by
    unfold variance diag
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have he := drift_identity h hp
  rw [score_sq] at he
  linarith only [he, hv, mixed_loss h.src hp]

/-- Lemma 11, including the factor 5/7, from the unnormalized edge rows. -/
theorem strict_increase_cone (h : ConeEdge I X Y) (hp : 0 < X.h) :
    5 / (7 * (1 + z X)) * variance I.n (p X) ≤ z Y - z X := by
  have hz := (z_range h.src hp).1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm (z Y - z X)]
  exact drift_cross h hp

/-- Specialization to the guarded relation used by Proposition 12. -/
theorem strict_increase (h : Edge I X Y) :
    5 / (7 * (1 + z X)) * variance I.n (p X) ≤ z Y - z X :=
  strict_increase_cone h.cone (lt_of_lt_of_le zero_lt_one h.guard)

end Drift

section Bound
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I : Instance} {X Y : State K}

/-- Rounding changes one coordinate by at most twice its contribution
to the unweighted sum of variances. -/
private lemma rounding {x : K} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    let b : ℕ := if 2 * x ≤ 1 then 0 else 1
    x - b ≤ 2 * (x * (1 - x)) ∧ (b : K) - x ≤ 2 * (x * (1 - x)) := by
  dsimp
  split
  · rename_i h
    simp only [Nat.cast_zero]
    constructor <;> nlinarith [mul_nonneg h0 (sub_nonneg.mpr h)]
  · rename_i h
    simp only [Nat.cast_one]
    constructor <;>
      nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr h1)]

private lemma variance_nonneg (hx : Cone I X) (hp : 0 < X.h) :
    0 ≤ variance I.n (p X) := by
  unfold variance diag
  apply Finset.sum_nonneg
  intro i hi
  obtain ⟨hl, hu⟩ := p_range hx hp i (mem_range.mp hi)
  exact mul_nonneg (sq_nonneg _) (mul_nonneg hl (sub_nonneg.mpr hu))

private lemma component_le (hx : Cone I X) (hp : 0 < X.h) {i : ℕ} (hi : i < I.n) :
    p X i * (1 - p X i) ≤ variance I.n (p X) := by
  have hw : 1 ≤ (weight i : K) := by
    exact_mod_cast (show 1 ≤ weight i by have := weight_sum i; omega)
  have hn (j : ℕ) (hj : j < I.n) : 0 ≤ p X j * (1 - p X j) := by
    obtain ⟨hl, hu⟩ := p_range hx hp j hj
    exact mul_nonneg hl (sub_nonneg.mpr hu)
  refine (le_mul_of_one_le_left (hn i hi) (one_le_pow₀ (n := 2) hw)).trans ?_
  unfold variance diag
  apply Finset.single_le_sum _ (mem_range.mpr hi)
  exact fun j hj => mul_nonneg (sq_nonneg _) (hn j (mem_range.mp hj))

omit [IsStrictOrderedRing K] in
private lemma balance_p (hx : Cone I X) (hp : 0 < X.h) :
    ∑ i ∈ range I.n, (I.a i : K) * p X i = I.target := by
  calc
    _ = (∑ i ∈ range I.n, (I.a i : K) * X.u i) * X.h⁻¹ := by
      simp only [Finset.sum_mul, p, div_eq_mul_inv, mul_assoc]
    _ = _ := by rw [hx.balance, mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]

/-- In a negative instance any rounded vector misses the integer target by
at least one. This supplies a uniform gap even over non-Archimedean fields. -/
theorem variance_gap (hn : ¬Solvable I) (hx : Cone I X) (hp : 0 < X.h) :
    1 ≤ (mass I : K) * (2 * variance I.n (p X)) := by
  let b : ℕ → ℕ := fun i => if 2 * p X i ≤ 1 then 0 else 1
  let r : ℕ := ∑ i ∈ range I.n, I.a i * b i
  have hr : r ≠ I.target := by
    refine fun h => hn ⟨b, ?_, h⟩
    intro i _
    unfold b
    split <;> simp
  have hb : (∑ i ∈ range I.n, (I.a i : K) * b i) = r := by
    simp only [r, Nat.cast_sum, Nat.cast_mul]
  let d := 2 * variance I.n (p X)
  have hd (i : ℕ) (hi : i ∈ range I.n) :
      (I.a i : K) * p X i - I.a i * b i ≤ I.a i * d ∧
      (I.a i : K) * b i - I.a i * p X i ≤ I.a i * d := by
    have h := p_range hx hp i (mem_range.mp hi)
    have h' := rounding h.1 h.2
    have hl : 2 * (p X i * (1 - p X i)) ≤ d :=
      mul_le_mul_of_nonneg_left (component_le hx hp (mem_range.mp hi)) (by norm_num)
    rw [← mul_sub, ← mul_sub]
    exact ⟨mul_le_mul_of_nonneg_left (h'.1.trans hl) (Nat.cast_nonneg _),
      mul_le_mul_of_nonneg_left (h'.2.trans hl) (Nat.cast_nonneg _)⟩
  have ha : (∑ i ∈ range I.n, (I.a i : K)) = mass I := by rw [mass, Nat.cast_sum]
  change 1 ≤ (mass I : K) * d
  rcases lt_or_gt_of_ne hr with h | h
  · have hs := Finset.sum_le_sum fun i hi => (hd i hi).1
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ha, balance_p hx hp, hb] at hs
    have hg : (r : K) + 1 ≤ I.target := by exact_mod_cast Nat.succ_le_of_lt h
    linarith only [hg, hs]
  · have hs := Finset.sum_le_sum fun i hi => (hd i hi).2
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ha, balance_p hx hp, hb] at hs
    have hg : (I.target : K) + 1 ≤ r := by exact_mod_cast Nat.succ_le_of_lt h
    linarith only [hg, hs]

def factor (I : Instance) : ℕ := mass I * 2 * 7 * (1 + width I.n)
def lengthBound (I : Instance) : ℕ := factor I * width I.n

private lemma step_gap (hn : ¬Solvable I) (h : Edge I X Y) :
    1 ≤ (factor I : K) * (z Y - z X) := by
  have hp := lt_of_lt_of_le zero_lt_one h.guard
  obtain ⟨hz, hu⟩ := z_range h.src hp
  have hv := variance_nonneg h.src hp
  have hs : 0 ≤ z Y - z X :=
    le_trans (by positivity) (strict_increase h)
  have hg : variance I.n (p X) ≤ 7 * (1 + (width I.n : K)) * (z Y - z X) := by
    have ht := mul_le_mul_of_nonneg_right hu hs
    linarith only [hv, ht, drift_cross h.cone hp]
  refine (variance_gap hn h.src hp).trans ?_
  have hmul := mul_le_mul_of_nonneg_left hg (show 0 ≤ (mass I : K) * 2 by positivity)
  simp only [factor, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  linarith only [hmul]

/-- Proposition 12, negative case. A bound on the number of transitions
that depends only on the instance, with no restriction on the initial state. -/
theorem no_bound (hn : ¬Solvable I) (X : ℕ → State K) (l : ℕ)
    (path : ∀ t < l, Edge I (X t) (X (t + 1))) : l ≤ lengthBound I := by
  by_cases hl : l = 0
  · exact hl ▸ Nat.zero_le _
  have hstart := path 0 (Nat.pos_of_ne_zero hl)
  have hr (t : ℕ) (ht : t ≤ l) : 0 ≤ z (X t) ∧ z (X t) ≤ width I.n := by
    cases t with
    | zero => exact z_range hstart.src (lt_of_lt_of_le zero_lt_one hstart.guard)
    | succ t => exact z_range (path t ht).dst (height_pos (path t ht))
  have ht (t : ℕ) (h : t ≤ l) : (t : K) ≤ (factor I : K) * z (X t) := by
    induction t with
    | zero =>
      rw [Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (hr 0 h).1
    | succ t ih =>
      rw [Nat.cast_succ]
      linarith only [ih (Nat.le_of_succ_le h), step_gap hn (path t h)]
  have he := (ht l le_rfl).trans
    (mul_le_mul_of_nonneg_left (hr l le_rfl).2 (Nat.cast_nonneg _))
  unfold lengthBound
  exact_mod_cast he

end Bound

/-- Proposition 12 with the two domains as stated in the manuscript. -/
theorem path_gap (I : Instance) :
    (Solvable I → ∃ X : ℕ → State ℤ, ∀ t, Edge I (X t) (X (t + 1))) ∧
    (¬Solvable I → ∃ N : ℕ, ∀ (X : ℕ → State ℝ) (l : ℕ),
      (∀ t < l, Edge I (X t) (X (t + 1))) → l ≤ N) :=
  ⟨yes_run I, fun h => ⟨lengthBound I, no_bound h⟩⟩

/-- Existence of infinite runs over an ordered field is equivalent to
a positive instance. This includes both the rational and real variants. -/
theorem infinite_iff (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (I : Instance) :
    (∃ X : ℕ → State K, ∀ t, Edge I (X t) (X (t + 1))) ↔ Solvable I := by
  refine ⟨?_, yes_run I⟩
  rintro ⟨X, hx⟩
  by_contra hn
  exact Nat.not_succ_le_self _ (no_bound hn X (lengthBound I + 1) (fun t _ => hx t))

def grid (q : ℕ) (X : State ℤ) : State ℚ :=
  ⟨X.h / (q : ℚ), fun i => X.u i / (q : ℚ),
    fun i j => X.v i j / (q : ℚ), X.q / (q : ℚ)⟩

private lemma cone_embed {I : Instance} {X : State ℤ} (h : Cone I X) :
    Cone I (grid 1 X) := by
  constructor
  · simpa [grid] using h.h_nonneg
  · intro i hi
    simp only [grid, Nat.cast_one, div_one]
    exact_mod_cast h.u_range i hi
  · intro i hi j hj
    simp only [grid, Nat.cast_one, div_one]
    exact_mod_cast h.v_range i hi j hj
  · simp only [grid, Nat.cast_one, div_one, h.score_eq, score,
      Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  · simp only [grid, Nat.cast_one, div_one]
    exact_mod_cast h.balance

private lemma edge_embed {I : Instance} {X Y : State ℤ} (h : Edge I X Y) :
    Edge I (grid 1 X) (grid 1 Y) := by
  refine ⟨cone_embed h.src, cone_embed h.dst, ?_, ?_, ?_⟩
  · simp only [grid, Nat.cast_one, div_one]
    exact_mod_cast h.guard
  · simp only [grid, Nat.cast_one, div_one, h.height, Int.cast_add]
  · simp only [grid, Nat.cast_one, div_one, h.step, diag, mixed, Int.cast_add,
      Int.cast_mul, Int.cast_sum, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]

theorem integer_iff (I : Instance) :
    (∃ X : ℕ → State ℤ, ∀ t, Edge I (X t) (X (t + 1))) ↔ Solvable I := by
  refine ⟨?_, yes_run I⟩
  rintro ⟨X, hx⟩
  exact (infinite_iff ℚ I).mp ⟨fun t => grid 1 (X t), fun t => edge_embed (hx t)⟩

/-- The denominator is chosen once for the entire run. -/
theorem common_grid_iff (I : Instance) :
    (∃ q : ℕ, 0 < q ∧ ∃ X : ℕ → State ℤ,
      ∀ t, Edge I (grid q (X t)) (grid q (X (t + 1)))) ↔ Solvable I := by
  constructor
  · rintro ⟨q, _, X, hx⟩
    exact (infinite_iff ℚ I).mp ⟨fun t => grid q (X t), hx⟩
  · intro hs
    obtain ⟨X, hx⟩ := (integer_iff I).mpr hs
    exact ⟨1, Nat.one_pos, X, fun t => edge_embed (hx t)⟩

end SLC.Fields
