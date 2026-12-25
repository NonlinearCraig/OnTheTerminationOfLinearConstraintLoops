module

public import Matveev.MahlerDet
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Algebraic integers of degree at most 4 and small Mahler measure

If `x` is an algebraic integer of degree `d ∈ {2, 3, 4}` with `∏ max(1, |σx|) ≤ 1.22` (`d = 2`) or `≤ 1.12`
(`d = 3, 4`), then `x^120 = 1` (`pow_eq_one_of_small`).

Pad the conjugates of `x` with `1`s to four numbers `z_i`. Their elementary symmetric functions are integers
`|e₁| ≤ 4`, `|e₂| ≤ 6`, `|e₃| ≤ 4`, `|e₄| = 1`, and their power sums `t_k` are integers with
`|t_k − (4 − d)| ≤ d − 1 + M^k`. The kernel checks (`checkAll`) that for each of these 2106 polynomials either
one of the first power sums violates the bound or `t_{k+120} = t_k` for `k = 1, …, 4`. In the second case
`Σ σ(x)^k (σ(x)^120 − 1) = 0` for `k = 1, …, 4`, and the Vandermonde determinant gives `x^120 = 1`.
-/

@[expose] public section

open NumberField Module Matrix Finset Polynomial

namespace Matveev.SmallDegree

section Check

/-- Four consecutive power sums. -/
abbrev St := ℤ × ℤ × ℤ × ℤ

/-- The recurrence `t_{k+4} = a t_{k+3} − b t_{k+2} + c t_{k+1} − e t_k`. -/
def step (a b c e : ℤ) (s : St) : St :=
  (s.2.1, s.2.2.1, s.2.2.2, a * s.2.2.2 - b * s.2.2.1 + c * s.2.1 - e * s.1)

/-- The first power sums, by Newton's identities. -/
def init (a b c e : ℤ) : St :=
  (a, a * a - 2 * b, a * (a * a - 2 * b) - b * a + 3 * c,
    a * (a * (a * a - 2 * b) - b * a + 3 * c) - b * (a * a - 2 * b) + c * a - 4 * e)

/-- The power sums lie in the given intervals. -/
def inB (a b c e : ℤ) : List (ℤ × ℤ) → St → Bool
  | [], _ => true
  | (lo, hi) :: l, s => (decide (lo ≤ s.1) && decide (s.1 ≤ hi)) && inB a b c e l (step a b c e s)

/-- `n` steps. -/
def iter (a b c e : ℤ) : ℕ → St → St
  | 0, s => s
  | n + 1, s => iter a b c e n (step a b c e s)

/-- The power sums leave the intervals, or are periodic with period `120`. -/
def check (l : List (ℤ × ℤ)) (a b c e : ℤ) : Bool :=
  !(inB a b c e l (init a b c e)) || decide (iter a b c e 120 (init a b c e) = init a b c e)

/-- The check for all the polynomials. -/
def checkAll (l : List (ℤ × ℤ)) : Bool :=
  (List.range 9).all fun a ↦ (List.range 13).all fun b ↦ (List.range 9).all fun c ↦
    check l ((a : ℤ) - 4) ((b : ℤ) - 6) ((c : ℤ) - 4) 1 &&
    check l ((a : ℤ) - 4) ((b : ℤ) - 6) ((c : ℤ) - 4) (-1)

/-- `|t_k| ≤ 3 + 1.12^k`, `k ≤ 8`. -/
def bounds34 : List (ℤ × ℤ) :=
  [(-4, 4), (-4, 4), (-4, 4), (-4, 4), (-4, 4), (-4, 4), (-5, 5), (-5, 5)]

/-- `|t_k − 2| ≤ 1 + 1.22^k`, `k ≤ 16`. -/
def bounds2 : List (ℤ × ℤ) :=
  [(0, 4), (0, 4), (0, 4), (-1, 5), (-1, 5), (-2, 6), (-3, 7), (-3, 7), (-4, 8), (-6, 10), (-7, 11),
    (-9, 13), (-12, 16), (-15, 19), (-18, 22), (-23, 27)]

lemma checkAll34 : checkAll bounds34 = true := by decide +kernel

lemma checkAll2 : checkAll bounds2 = true := by decide +kernel

lemma check_of_checkAll {l : List (ℤ × ℤ)} (h : checkAll l = true) {a b c e : ℤ} (ha : |a| ≤ 4)
    (hb : |b| ≤ 6) (hc : |c| ≤ 4) (he : e = 1 ∨ e = -1) : check l a b c e = true := by
  rw [abs_le] at ha hb hc
  simp only [checkAll, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  have h1 := h (a + 4).toNat (by omega) (b + 6).toNat (by omega) (c + 4).toNat (by omega)
  have ea : (((a + 4).toNat : ℕ) : ℤ) - 4 = a := by omega
  have eb : (((b + 6).toNat : ℕ) : ℤ) - 6 = b := by omega
  have ec : (((c + 4).toNat : ℕ) : ℤ) - 4 = c := by omega
  rw [ea, eb, ec] at h1
  rcases he with rfl | rfl
  · exact h1.1
  · exact h1.2

end Check

section PowerSums

/-- The power sums of four numbers. -/
noncomputable def ps (z : Fin 4 → ℂ) (k : ℕ) : ℂ := ∑ i, z i ^ k

/-- The state `s` contains the power sums `t_k, …, t_{k+3}`. -/
def Holds (z : Fin 4 → ℂ) (k : ℕ) (s : St) : Prop :=
  ps z k = s.1 ∧ ps z (k + 1) = s.2.1 ∧ ps z (k + 2) = s.2.2.1 ∧ ps z (k + 3) = s.2.2.2

variable {z : Fin 4 → ℂ} {a b c e : ℤ}

/-- The elementary symmetric functions of the `z_i` are `a, b, c, e`. -/
def Sym (z : Fin 4 → ℂ) (a b c e : ℤ) : Prop :=
  z 0 + z 1 + z 2 + z 3 = a ∧
  z 0 * z 1 + z 0 * z 2 + z 0 * z 3 + z 1 * z 2 + z 1 * z 3 + z 2 * z 3 = b ∧
  z 0 * z 1 * z 2 + z 0 * z 1 * z 3 + z 0 * z 2 * z 3 + z 1 * z 2 * z 3 = c ∧
  z 0 * z 1 * z 2 * z 3 = e

lemma ps_rec (h : Sym z a b c e) (k : ℕ) :
    ps z (k + 4) = a * ps z (k + 3) - b * ps z (k + 2) + c * ps z (k + 1) - e * ps z k := by
  obtain ⟨ha, hb, hc, he⟩ := h
  simp only [ps, Fin.sum_univ_four, ← ha, ← hb, ← hc, ← he, pow_succ]
  ring

lemma holds_init (h : Sym z a b c e) : Holds z 1 (init a b c e) := by
  obtain ⟨ha, hb, hc, he⟩ := h
  simp only [Holds, init, ps, Fin.sum_univ_four]
  push_cast
  rw [← ha, ← hb, ← hc, ← he]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

lemma holds_step (h : Sym z a b c e) {k : ℕ} {s : St} (hs : Holds z k s) :
    Holds z (k + 1) (step a b c e s) := by
  obtain ⟨h0, h1, h2, h3⟩ := hs
  refine ⟨h1, h2, h3, ?_⟩
  have := ps_rec h k
  rw [h0, h1, h2, h3] at this
  simp only [step]
  push_cast
  exact this

lemma holds_iter (h : Sym z a b c e) (n : ℕ) {k : ℕ} {s : St} (hs : Holds z k s) :
    Holds z (k + n) (iter a b c e n s) := by
  induction n generalizing k s with
  | zero => exact hs
  | succ n ih =>
    have := ih (holds_step h hs)
    rwa [show k + 1 + n = k + (n + 1) by ring] at this

/-- The bounds of the list hold for the power sums `t_k, t_{k+1}, …`. -/
lemma inB_of_bounds (h : Sym z a b c e) (l : List (ℤ × ℤ)) {k : ℕ} {s : St} (hs : Holds z k s)
    (hb : ∀ i (hi : i < l.length), ((l[i].1 : ℤ) : ℝ) - 1 < (ps z (k + i)).re ∧
      (ps z (k + i)).re < (l[i].2 : ℝ) + 1) : inB a b c e l s = true := by
  induction l generalizing k s with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨lo, hi⟩ := x
    simp only [inB, Bool.and_eq_true, decide_eq_true_eq]
    have h0 := hb 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at h0
    rw [hs.1, Complex.intCast_re] at h0
    refine ⟨⟨?_, ?_⟩, ih (holds_step h hs) fun i hi' ↦ ?_⟩
    · have : lo - 1 < s.1 := by exact_mod_cast h0.1
      omega
    · have : s.1 < hi + 1 := by exact_mod_cast h0.2
      omega
    · have h1 := hb (i + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at h1
      rwa [show k + (i + 1) = k + 1 + i by ring] at h1

/-- The conclusion of the check: the power sums are periodic. -/
lemma periodic (h : Sym z a b c e) {l : List (ℤ × ℤ)} (hl : checkAll l = true) (ha : |a| ≤ 4)
    (hb : |b| ≤ 6) (hc : |c| ≤ 4) (he : e = 1 ∨ e = -1)
    (hbd : ∀ i (hi : i < l.length), ((l[i].1 : ℤ) : ℝ) - 1 < (ps z (1 + i)).re ∧
      (ps z (1 + i)).re < (l[i].2 : ℝ) + 1) (k : ℕ) (hk1 : 1 ≤ k) :
    ps z (k + 120) = ps z k := by
  have hch := check_of_checkAll hl ha hb hc he
  have hin := inB_of_bounds h l (holds_init h) hbd
  simp only [check, hin, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hch
  have h1 := holds_iter h 120 (holds_init h)
  rw [hch] at h1
  have h0 := holds_init h
  have h4 : ∀ j, ps z (1 + j + 120) = ps z (1 + j) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      match j, ih with
      | 0, _ => rw [show 1 + 0 + 120 = 1 + 120 from rfl, h1.1, h0.1]
      | 1, _ => rw [show 1 + 1 + 120 = 1 + 120 + 1 from rfl, h1.2.1, h0.2.1]
      | 2, _ => rw [show 1 + 2 + 120 = 1 + 120 + 2 from rfl, h1.2.2.1, h0.2.2.1]
      | 3, _ => rw [show 1 + 3 + 120 = 1 + 120 + 3 from rfl, h1.2.2.2, h0.2.2.2]
      | (m + 4), ih =>
        have e0 := ih m (by omega)
        have e1 := ih (m + 1) (by omega)
        have e2 := ih (m + 2) (by omega)
        have e3 := ih (m + 3) (by omega)
        have r1 := ps_rec h (1 + m + 120)
        have r2 := ps_rec h (1 + m)
        rw [show 1 + (m + 4) + 120 = 1 + m + 120 + 4 by ring, r1,
          show 1 + m + 120 + 3 = 1 + (m + 3) + 120 by ring,
          show 1 + m + 120 + 2 = 1 + (m + 2) + 120 by ring,
          show 1 + m + 120 + 1 = 1 + (m + 1) + 120 by ring, e0, e1, e2, e3,
          show 1 + (m + 4) = 1 + m + 4 by ring, r2,
          show 1 + m + 3 = 1 + (m + 3) by ring, show 1 + m + 2 = 1 + (m + 2) by ring,
          show 1 + m + 1 = 1 + (m + 1) by ring]
  obtain ⟨j, rfl⟩ : ∃ j, k = 1 + j := ⟨k - 1, by omega⟩
  exact h4 j

end PowerSums

section Bounds

/-- `Σ m_i^k ≤ 3 + (∏ m_i)^k` for `m_i ≥ 1`. -/
lemma sum_pow_le (m : Fin 4 → ℝ) (hm : ∀ i, 1 ≤ m i) (k : ℕ) :
    ∑ i, m i ^ k ≤ 3 + (∏ i, m i) ^ k := by
  have h : ∀ i, 1 ≤ m i ^ k := fun i ↦ one_le_pow₀ (hm i)
  rw [Fin.sum_univ_four, Fin.prod_univ_four, mul_pow, mul_pow, mul_pow]
  have h01 : m 0 ^ k + m 1 ^ k ≤ 1 + m 0 ^ k * m 1 ^ k := by nlinarith [h 0, h 1]
  have g1 : 1 ≤ m 0 ^ k * m 1 ^ k := one_le_mul_of_one_le_of_one_le (h 0) (h 1)
  have h2 : m 0 ^ k * m 1 ^ k + m 2 ^ k ≤ 1 + m 0 ^ k * m 1 ^ k * m 2 ^ k := by nlinarith [h 2]
  have g2 : 1 ≤ m 0 ^ k * m 1 ^ k * m 2 ^ k := one_le_mul_of_one_le_of_one_le g1 (h 2)
  have h3 : m 0 ^ k * m 1 ^ k * m 2 ^ k + m 3 ^ k ≤ 1 + m 0 ^ k * m 1 ^ k * m 2 ^ k * m 3 ^ k := by
    nlinarith [h 3]
  linarith

variable {z : Fin 4 → ℂ} {a b c e : ℤ}

/-- Bounds for the elementary symmetric functions. -/
lemma sym_bounds (h : Sym z a b c e) {M : ℝ} (hM : ∏ i, max ‖z i‖ 1 ≤ M) (hM2 : M < 5 / 4)
    (he0 : e ≠ 0) : |a| ≤ 4 ∧ |b| ≤ 6 ∧ |c| ≤ 4 ∧ (e = 1 ∨ e = -1) := by
  obtain ⟨ha, hb, hc, he⟩ := h
  set m : Fin 4 → ℝ := fun i ↦ max ‖z i‖ 1 with hm
  have hm1 : ∀ i, 1 ≤ m i := fun i ↦ le_max_right _ _
  have hmz : ∀ i, ‖z i‖ ≤ m i := fun i ↦ le_max_left _ _
  have hm0 : ∀ i, 0 ≤ m i := fun i ↦ zero_le_one.trans (hm1 i)
  have hP : m 0 * m 1 * m 2 * m 3 ≤ M := by rwa [Fin.prod_univ_four] at hM
  set P := m 0 * m 1 * m 2 * m 3 with hPd
  have key : ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → x + y ≤ 1 + x * y := fun x y hx hy ↦ by nlinarith
  have g01 := one_le_mul_of_one_le_of_one_le (hm1 0) (hm1 1)
  have g02 := one_le_mul_of_one_le_of_one_le (hm1 0) (hm1 2)
  have g03 := one_le_mul_of_one_le_of_one_le (hm1 0) (hm1 3)
  have g12 := one_le_mul_of_one_le_of_one_le (hm1 1) (hm1 2)
  have g13 := one_le_mul_of_one_le_of_one_le (hm1 1) (hm1 3)
  have g23 := one_le_mul_of_one_le_of_one_le (hm1 2) (hm1 3)
  have n2 : ∀ i j, ‖z i * z j‖ ≤ m i * m j := fun i j ↦ by
    rw [norm_mul]; exact mul_le_mul (hmz i) (hmz j) (norm_nonneg _) (hm0 i)
  have n3 : ∀ i j l, ‖z i * z j * z l‖ ≤ m i * m j * m l := fun i j l ↦ by
    rw [norm_mul]
    exact mul_le_mul (n2 i j) (hmz l) (norm_nonneg _) (mul_nonneg (hm0 i) (hm0 j))
  have hcast : ∀ w : ℤ, ‖(w : ℂ)‖ = ((|w| : ℤ) : ℝ) := fun w ↦ by
    rw [Complex.norm_intCast, Int.cast_abs]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : ‖(a : ℂ)‖ ≤ m 0 + m 1 + m 2 + m 3 := by
      rw [← ha]
      exact (norm_add₄_le).trans (by linarith [hmz 0, hmz 1, hmz 2, hmz 3])
    have h2 : m 0 + m 1 + m 2 + m 3 ≤ 3 + P := by
      have e1 := key _ _ (hm1 0) (hm1 1)
      have e2 := key _ _ (hm1 2) (hm1 3)
      have e3 := key _ _ g01 g23
      have : m 0 * m 1 * (m 2 * m 3) = P := by rw [hPd]; ring
      linarith
    rw [hcast] at h1
    have : ((|a| : ℤ) : ℝ) < 5 := by linarith
    have : |a| < 5 := by exact_mod_cast this
    omega
  · have h1 : ‖(b : ℂ)‖ ≤ (m 0 * m 1 + m 2 * m 3) + (m 0 * m 2 + m 1 * m 3) +
        (m 0 * m 3 + m 1 * m 2) := by
      rw [← hb]
      calc _ ≤ ‖z 0 * z 1‖ + ‖z 0 * z 2‖ + ‖z 0 * z 3‖ + ‖z 1 * z 2‖ + ‖z 1 * z 3‖ + ‖z 2 * z 3‖ := by
            refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
            refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
            exact norm_add₄_le
        _ ≤ _ := by linarith [n2 0 1, n2 0 2, n2 0 3, n2 1 2, n2 1 3, n2 2 3]
    have e1 := key _ _ g01 g23
    have e2 := key _ _ g02 g13
    have e3 := key _ _ g03 g12
    have p1 : m 0 * m 1 * (m 2 * m 3) = P := by rw [hPd]; ring
    have p2 : m 0 * m 2 * (m 1 * m 3) = P := by rw [hPd]; ring
    have p3 : m 0 * m 3 * (m 1 * m 2) = P := by rw [hPd]; ring
    rw [hcast] at h1
    have : ((|b| : ℤ) : ℝ) < 7 := by linarith
    have : |b| < 7 := by exact_mod_cast this
    omega
  · have h1 : ‖(c : ℂ)‖ ≤ m 0 * m 1 * m 2 + m 0 * m 1 * m 3 + m 0 * m 2 * m 3 + m 1 * m 2 * m 3 := by
      rw [← hc]
      exact (norm_add₄_le).trans (by linarith [n3 0 1 2, n3 0 1 3, n3 0 2 3, n3 1 2 3])
    have q0 : m 0 * m 1 * m 2 ≤ P :=
      le_mul_of_one_le_right (mul_nonneg (mul_nonneg (hm0 0) (hm0 1)) (hm0 2)) (hm1 3)
    have q1 : m 0 * m 1 * m 3 ≤ P := by
      have : P = m 0 * m 1 * m 3 * m 2 := by rw [hPd]; ring
      rw [this]
      exact le_mul_of_one_le_right (mul_nonneg (mul_nonneg (hm0 0) (hm0 1)) (hm0 3)) (hm1 2)
    have q2 : m 0 * m 2 * m 3 ≤ P := by
      have : P = m 0 * m 2 * m 3 * m 1 := by rw [hPd]; ring
      rw [this]
      exact le_mul_of_one_le_right (mul_nonneg (mul_nonneg (hm0 0) (hm0 2)) (hm0 3)) (hm1 1)
    have q3 : m 1 * m 2 * m 3 ≤ P := by
      have : P = m 1 * m 2 * m 3 * m 0 := by rw [hPd]; ring
      rw [this]
      exact le_mul_of_one_le_right (mul_nonneg (mul_nonneg (hm0 1) (hm0 2)) (hm0 3)) (hm1 0)
    rw [hcast] at h1
    have : ((|c| : ℤ) : ℝ) < 5 := by linarith
    have : |c| < 5 := by exact_mod_cast this
    omega
  · have h1 : ‖(e : ℂ)‖ ≤ P := by
      rw [← he, norm_mul]
      exact mul_le_mul (n3 0 1 2) (hmz 3) (norm_nonneg _)
        (mul_nonneg (mul_nonneg (hm0 0) (hm0 1)) (hm0 2))
    rw [hcast] at h1
    have : ((|e| : ℤ) : ℝ) < 2 := by linarith
    have h2 : |e| < 2 := by exact_mod_cast this
    rw [abs_lt] at h2
    omega

end Bounds

section Field

variable {K : Type*} [Field K] [NumberField K]

/-- The embeddings separate the generator. -/
lemma embedding_injective {x : K} (hx : IntermediateField.adjoin ℚ {x} = ⊤) :
    Function.Injective fun σ : K →+* ℂ ↦ σ x := by
  classical
  intro σ τ hστ
  by_contra hne
  have hcard : Fintype.card (K →+* ℂ) = finrank ℚ K := Embeddings.card K ℂ
  let e : Fin (finrank ℚ K) ≃ (K →+* ℂ) := (Fintype.equivFinOfCardEq hcard).symm
  have hli := (MahlerDet.linearIndependent_pow hx).comp e.symm e.symm.injective
  refine DiscHeight.det_emb_ne_zero _ hli (det_zero_of_row_eq hne ?_)
  funext τ'
  have h : σ x = τ x := hστ
  simp [DiscHeight.emb, h]

/-- The minimal polynomial of a generator is the product over the embeddings. -/
lemma minpoly_map_eq (x : 𝓞 K) (hx : IntermediateField.adjoin ℚ {(x : K)} = ⊤) :
    (minpoly ℤ (x : K)).map (Int.castRingHom ℂ) = ∏ σ : K →+* ℂ, (X - C (σ (x : K))) := by
  classical
  have hint : IsIntegral ℤ (x : K) := x.isIntegral_coe
  have hintQ : IsIntegral ℚ (x : K) := Algebra.IsIntegral.isIntegral _
  have hmap : minpoly ℚ (x : K) = (minpoly ℤ (x : K)).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  have hmonic : (minpoly ℤ (x : K)).Monic := minpoly.monic hint
  have hdeg : (minpoly ℤ (x : K)).natDegree = finrank ℚ K := by
    rw [← hmonic.natDegree_map (algebraMap ℤ ℚ), ← hmap, ← IntermediateField.adjoin.finrank hintQ, hx,
      IntermediateField.finrank_top']
  have hcard : Fintype.card (K →+* ℂ) = finrank ℚ K := Embeddings.card K ℂ
  set F := (minpoly ℤ (x : K)).map (Int.castRingHom ℂ) with hF
  set G := ∏ σ : K →+* ℂ, (X - C (σ (x : K))) with hG
  have hFm : F.Monic := hmonic.map _
  have hGm : G.Monic := monic_prod_of_monic _ _ fun σ _ ↦ monic_X_sub_C _
  have hFd : F.natDegree = finrank ℚ K := by rw [hF, hmonic.natDegree_map, hdeg]
  have hGd : G.natDegree = finrank ℚ K := by
    rw [hG, natDegree_prod_of_monic _ _ fun σ _ ↦ monic_X_sub_C _]
    simp [hcard]
  have hinj := embedding_injective hx
  refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq
    ((univ : Finset (K →+* ℂ)).image fun σ ↦ σ (x : K)) ?_ ?_
  · rw [card_image_of_injective _ hinj, card_univ, hcard]
    have hpos : 0 < finrank ℚ K := finrank_pos
    have hdF : F.degree = (finrank ℚ K : ℕ) := by
      rw [degree_eq_natDegree hFm.ne_zero, hFd]
    have hdG : G.degree = (finrank ℚ K : ℕ) := by
      rw [degree_eq_natDegree hGm.ne_zero, hGd]
    have h := degree_sub_lt_left (hdF.trans hdG.symm) hFm.ne_zero
      (by rw [hFm.leadingCoeff, hGm.leadingCoeff])
    rwa [hdF] at h
  · intro y hy
    obtain ⟨σ, -, rfl⟩ := mem_image.mp hy
    have h1 : F.eval (σ (x : K)) = 0 := by
      have h := hom_eval₂ (minpoly ℤ (x : K)) (algebraMap ℤ K) σ (x : K)
      have h0 : eval₂ (algebraMap ℤ K) (x : K) (minpoly ℤ (x : K)) = 0 := minpoly.aeval ℤ (x : K)
      rw [h0, map_zero] at h
      rw [hF, eval_map, h]
      congr 1
      exact RingHom.ext_int _ _
    have h2 : G.eval (σ (x : K)) = 0 := by
      rw [hG, eval_prod]
      exact prod_eq_zero (mem_univ σ) (by simp)
    rw [h1, h2]

/-- The elementary symmetric functions from the polynomial. -/
lemma sym_of_poly {z : Fin 4 → ℂ} (g : ℤ[X])
    (hg : g.map (Int.castRingHom ℂ) = ∏ i, (X - C (z i))) :
    Sym z (-g.coeff 3) (g.coeff 2) (-g.coeff 1) (g.coeff 0) := by
  have hexp : ∏ i, (X - C (z i)) = X ^ 4 - C (z 0 + z 1 + z 2 + z 3) * X ^ 3 +
      C (z 0 * z 1 + z 0 * z 2 + z 0 * z 3 + z 1 * z 2 + z 1 * z 3 + z 2 * z 3) * X ^ 2 -
      C (z 0 * z 1 * z 2 + z 0 * z 1 * z 3 + z 0 * z 2 * z 3 + z 1 * z 2 * z 3) * X +
      C (z 0 * z 1 * z 2 * z 3) := by
    rw [Fin.prod_univ_four]
    simp only [map_add, map_mul]
    ring
  rw [hexp] at hg
  have hc : ∀ k, ((g.coeff k : ℤ) : ℂ) = (g.map (Int.castRingHom ℂ)).coeff k := fun k ↦ by
    rw [coeff_map]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · push_cast
    rw [hc, hg]
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  · rw [hc, hg]
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  · push_cast
    rw [hc, hg]
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  · rw [hc, hg]
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num

/-- The conclusion for a generator, from bounds for the padded power sums. -/
lemma pow_eq_one_core (x : 𝓞 K) (hx : IntermediateField.adjoin ℚ {(x : K)} = ⊤) (hx0 : x ≠ 0)
    {d' : ℕ} (hd : finrank ℚ K + d' = 4) {M : ℝ}
    (hM : ∏ σ : K →+* ℂ, max ‖σ (x : K)‖ 1 ≤ M) (hM2 : M < 5 / 4) {l : List (ℤ × ℤ)}
    (hl : checkAll l = true)
    (hbd : ∀ i (hi : i < l.length), ((l[i].1 : ℤ) : ℝ) - 1 < d' - ((3 - d' : ℝ) + M ^ (1 + i)) ∧
      d' + ((3 - d' : ℝ) + M ^ (1 + i)) < (l[i].2 : ℝ) + 1) : (x : K) ^ 120 = 1 := by
  classical
  have hcard : Fintype.card (K →+* ℂ) = finrank ℚ K := Embeddings.card K ℂ
  let e : Fin (finrank ℚ K) ≃ (K →+* ℂ) := (Fintype.equivFinOfCardEq hcard).symm
  let v : Fin (finrank ℚ K + d') → ℂ := Fin.addCases (fun i ↦ e i (x : K)) (fun _ ↦ 1)
  let z : Fin 4 → ℂ := fun i ↦ v (finCongr hd.symm i)
  have hprod : ∀ {N : Type} [CommMonoid N] (F : ℂ → N),
      ∏ i, F (z i) = (∏ σ : K →+* ℂ, F (σ (x : K))) * F 1 ^ d' := by
    intro N _ F
    rw [(finCongr hd.symm).prod_comp (fun i ↦ F (v i)), Fin.prod_univ_add]
    simp only [v, Fin.addCases_left, Fin.addCases_right, prod_const, card_univ, Fintype.card_fin]
    rw [e.prod_comp (fun σ : K →+* ℂ ↦ F (σ (x : K)))]
  have hsum : ∀ {N : Type} [AddCommMonoid N] (F : ℂ → N),
      ∑ i, F (z i) = (∑ σ : K →+* ℂ, F (σ (x : K))) + d' • F 1 := by
    intro N _ F
    rw [(finCongr hd.symm).sum_comp (fun i ↦ F (v i)), Fin.sum_univ_add]
    simp only [v, Fin.addCases_left, Fin.addCases_right, sum_const, card_univ, Fintype.card_fin]
    rw [e.sum_comp (fun σ : K →+* ℂ ↦ F (σ (x : K)))]
  -- the elementary symmetric functions
  set g : ℤ[X] := minpoly ℤ (x : K) * (X - 1) ^ d' with hg
  have hgmap : g.map (Int.castRingHom ℂ) = ∏ i, (X - C (z i)) := by
    rw [hprod (fun y ↦ X - C y), hg, Polynomial.map_mul, Polynomial.map_pow, minpoly_map_eq x hx]
    simp
  have hsym := sym_of_poly g hgmap
  have hxK : (x : K) ≠ 0 := by simpa using hx0
  have hMz : ∏ i, max ‖z i‖ 1 ≤ M := by
    rw [hprod (fun y ↦ max ‖y‖ 1)]
    simpa using hM
  have he0 : g.coeff 0 ≠ 0 := by
    intro h
    have h4 := hsym.2.2.2
    rw [h, Int.cast_zero] at h4
    have h5 : ∏ i, z i = 0 := by rw [Fin.prod_univ_four]; exact h4
    rw [hprod (fun y ↦ y)] at h5
    simp only [one_pow, mul_one] at h5
    obtain ⟨σ, -, hσ⟩ := prod_eq_zero_iff.mp h5
    exact hxK ((map_eq_zero σ).mp hσ)
  obtain ⟨ba, bb, bc, be⟩ := sym_bounds hsym hMz hM2 he0
  -- the power sums
  have hps : ∀ k, ps z k = ∑ σ : K →+* ℂ, σ (x : K) ^ k + d' := fun k ↦ by
    rw [ps, hsum (fun y ↦ y ^ k)]
    simp
  have hre : ∀ k, |(ps z k).re - d'| ≤ (3 - d' : ℝ) + M ^ k := fun k ↦ by
    have h1 : ps z k - d' = ∑ σ : K →+* ℂ, σ (x : K) ^ k := by rw [hps]; ring
    have h2 : |(ps z k - d').re| ≤ ∑ σ : K →+* ℂ, max ‖σ (x : K)‖ 1 ^ k := by
      rw [h1]
      refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (sum_le_sum fun σ _ ↦ ?_))
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) k
    have h3 := sum_pow_le (fun i ↦ max ‖z i‖ 1) (fun i ↦ le_max_right _ _) k
    rw [hsum (fun y ↦ max ‖y‖ 1 ^ k)] at h3
    have h4 : (∏ i, max ‖z i‖ 1) ^ k ≤ M ^ k :=
      pow_le_pow_left₀ (prod_nonneg fun i _ ↦ zero_le_one.trans (le_max_right _ _)) hMz k
    simp only [norm_one, max_self, one_pow, nsmul_eq_mul, mul_one] at h3
    have h5 : (ps z k - d').re = (ps z k).re - d' := by
      rw [Complex.sub_re, Complex.natCast_re]
    rw [h5] at h2
    linarith
  have hper := periodic hsym hl (by simpa using ba) bb (by simpa using bc) be (fun i hi ↦ by
    have h1 := abs_le.mp (hre (1 + i))
    have h2 := hbd i hi
    constructor
    · linarith [h1.1, h2.1]
    · linarith [h1.2, h2.2])
  -- the conclusion
  have hzero : ∀ k, ∑ σ : K →+* ℂ, (σ (x : K) * (σ (x : K) ^ 120 - 1)) * σ (x : K) ^ k = 0 := by
    intro k
    have h := hper (k + 1) (by omega)
    rw [hps, hps] at h
    have h' : ∑ σ : K →+* ℂ, σ (x : K) ^ (k + 1 + 120) - ∑ σ : K →+* ℂ, σ (x : K) ^ (k + 1) = 0 := by
      linear_combination h
    rw [← h', ← sum_sub_distrib]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [pow_add, pow_succ]
    ring
  have hvan : (fun i ↦ e i (x : K) * (e i (x : K) ^ 120 - 1)) = 0 := by
    have hdet : (vandermonde fun i ↦ e i (x : K)).det ≠ 0 :=
      det_vandermonde_ne_zero_iff.mpr ((embedding_injective hx).comp e.injective)
    refine eq_zero_of_vecMul_eq_zero hdet ?_
    funext k
    have h := hzero k
    rw [← e.sum_comp] at h
    exact h
  have hpos : 0 < finrank ℚ K := finrank_pos
  have h0 := congrFun hvan ⟨0, hpos⟩
  set σ := e ⟨0, hpos⟩ with hσ
  have hσx : σ (x : K) ≠ 0 := (map_ne_zero σ).mpr hxK
  have h1 : σ (x : K) ^ 120 - 1 = 0 := (mul_eq_zero.mp h0).resolve_left hσx
  apply σ.injective
  rw [map_pow, map_one]
  linear_combination h1

/-- **Small degrees.** -/
theorem pow_eq_one_of_small (x : 𝓞 K) (hx : IntermediateField.adjoin ℚ {(x : K)} = ⊤) (hx0 : x ≠ 0)
    (hd : finrank ℚ K = 2 ∧ ∏ σ : K →+* ℂ, max ‖σ (x : K)‖ 1 ≤ 1.22 ∨
      (finrank ℚ K = 3 ∨ finrank ℚ K = 4) ∧ ∏ σ : K →+* ℂ, max ‖σ (x : K)‖ 1 ≤ 1.12) :
    (x : K) ^ 120 = 1 := by
  rcases hd with ⟨hd, hM⟩ | ⟨hd, hM⟩
  · refine pow_eq_one_core x hx hx0 (d' := 2) (by omega) hM (by norm_num) checkAll2 fun i hi ↦ ?_
    have hi' : i < 16 := hi
    interval_cases i <;> norm_num [bounds2]
  · rcases hd with hd | hd
    · refine pow_eq_one_core x hx hx0 (d' := 1) (by omega) hM (by norm_num) checkAll34 fun i hi ↦ ?_
      have hi' : i < 8 := hi
      interval_cases i <;> norm_num [bounds34]
    · refine pow_eq_one_core x hx hx0 (d' := 0) (by omega) hM (by norm_num) checkAll34 fun i hi ↦ ?_
      have hi' : i < 8 := hi
      interval_cases i <;> norm_num [bounds34]

end Field

end Matveev.SmallDegree
