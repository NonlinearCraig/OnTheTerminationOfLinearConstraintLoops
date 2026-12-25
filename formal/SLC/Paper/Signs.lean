import SLC.Paper.SignsDefs

/-!
# Signs on a shorter sequence (Lemma 20, p. 17)

A nonzero nonnegative filter whose output is zero can have a zero
constant term. Dropping such a term prepends one new output and shifts
all previous ones. Adding a nonnegative multiple of the old filter
controls the sign of this new output. Induction on any positive
coefficient's index gives the normalized filter, over the same field.
-/

namespace SLC.Paper.Signs

open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {m n : ℕ}



omit [IsStrictOrderedRing K] in
theorem signed_zero {t : ℕ → K} (h : ∀ i < m, t i = 0) : Signed m t :=
  ⟨1, Or.inl rfl, 0, Nat.zero_le _, fun _ hi => False.elim (Nat.not_lt_zero _ hi),
    fun i _ hi => h i hi⟩

theorem Signed.scale {t : ℕ → K} (h : Signed m t) {z : K} (hz : 0 < z) :
    Signed m (fun i => z * t i) := by
  obtain ⟨σ, hσ, p, hp, pos, vanish⟩ := h
  refine ⟨σ, hσ, p, hp, fun i hi => ?_, fun i h₁ h₂ => ?_⟩
  · rw [mul_left_comm]
    exact mul_pos hz (pos i hi)
  · simp only [vanish i h₁ h₂, mul_zero]

private theorem newFirst (hm : 0 < m) (u : ℕ → K) (hu : ∀ i, i+1 < m → u (i+1) = 0) :
    Signed m u := by
  rcases lt_trichotomy 0 (u 0) with pos | eq | neg
  · refine ⟨1, .inl rfl, 1, hm, ?_, ?_⟩
    · intro i hi
      rwa [show i = 0 by omega, one_mul]
    · rintro (_|i) h hi
      · omega
      · exact hu i hi
  · apply signed_zero
    rintro (_|i) hi
    · exact eq.symm
    · exact hu i hi
  · refine ⟨-1, .inr rfl, 1, hm, ?_, ?_⟩
    · intro i hi
      rw [show i = 0 by omega, neg_one_mul]
      exact neg_pos.mpr neg
    · rintro (_|i) h hi
      · omega
      · exact hu i hi

/-- A left shift of coefficients delays the output by one place.
Only the first new entry needs a choice of multiplier. -/
private theorem delay (hm : 0 < m) {t u : ℕ → K} (h : Signed m t)
    (next : ∀ i, u (i+1) = t i) :
    ∃ M : K, 0 ≤ M ∧ Signed m (fun i => u i + M * t i) := by
  obtain ⟨σ, hσ, p, hp, pos, vanish⟩ := h
  by_cases e : p = 0
  · refine ⟨0, le_rfl, ?_⟩
    simp only [zero_mul, add_zero]
    exact newFirst hm u fun i hi => (next i).trans (vanish i (by omega) (by omega))
  have h0 := pos 0 (by omega)
  let M := max 0 ((1 - σ * u 0) / (σ * t 0))
  have nonneg : 0 ≤ M := le_max_left _ _
  have bound : 1 - σ * u 0 ≤ M * (σ * t 0) :=
    (div_le_iff₀ h0).mp (le_max_right _ _)
  refine ⟨M, nonneg, σ, hσ, min (p+1) m, min_le_right _ _, ?_, ?_⟩
  · rintro (_|i) hi
    · rw [mul_add, mul_left_comm σ M]
      linarith only [bound]
    · dsimp only
      rw [next, mul_add, mul_left_comm σ M]
      refine add_pos_of_pos_of_nonneg (pos i (by omega)) (mul_nonneg nonneg ?_)
      by_cases small : i+1 < p
      · exact (pos _ small).le
      · rw [vanish (i+1) (by omega) (by omega), mul_zero]
  · rintro (_|i) lo hi
    · omega
    · dsimp only
      rw [next, vanish i (by omega) (by omega), vanish (i+1) (by omega) hi, mul_zero,
        add_zero]

private def lag (w : Fin n → K) (j : Fin n) : K :=
  if h : j.val+1 < n then w ⟨j.val+1, h⟩ else 0

def output (s : ℕ → K) (w : Fin n → K) (i : ℕ) : K :=
  ∑ j, w j * s (i+j.val)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem lag_output (s : ℕ → K) (hn : 0 < n) (w : Fin n → K) (h : w ⟨0, hn⟩ = 0)
    (i : ℕ) : output s (lag w) (i+1) = output s w i := by
  cases n with
  | zero => omega
  | succ n =>
    unfold output
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun j : Fin (n+1) => w j * s (i+j.val))]
    have hlast : lag w (Fin.last n) = 0 := by simp [lag]
    change w 0 = 0 at h
    rw [hlast, zero_mul, add_zero, h, zero_mul, zero_add]
    apply sum_congr rfl
    intro j _
    rw [show lag w j.castSucc = w j.succ from dif_pos (Nat.succ_lt_succ j.isLt)]
    rw [show i+1+j.castSucc.val = i+j.succ.val by simp only [Fin.val_castSucc, Fin.val_succ]; omega]

private theorem normalize (s : ℕ → K) (hn : 0 < n) {w : Fin n → K}
    (nn : ∀ j, 0 ≤ w j) (pos : 0 < w ⟨0, hn⟩) (ok : Signed m (output s w)) :
    ∃ c : Fin n → K, c ⟨0, hn⟩ = 1 ∧ (∀ j, 0 ≤ c j) ∧ Signed m (output s c) := by
  refine ⟨fun j => (w ⟨0, hn⟩)⁻¹ * w j, inv_mul_cancel₀ pos.ne',
    fun j => mul_nonneg (inv_pos.mpr pos).le (nn j), ?_⟩
  change Signed m (fun i => ∑ j, ((w ⟨0,hn⟩)⁻¹ * w j) * s (i + j.val))
  simpa only [output, mul_sum, mul_assoc] using ok.scale (inv_pos.mpr pos)

/-- Decrease a chosen positive coefficient's index while keeping its sign pattern. -/
private theorem normalize_at (s : ℕ → K) (hm : 0 < m) (hn : 0 < n) (k : ℕ)
    (hk : k < n) {w : Fin n → K} (nn : ∀ j, 0 ≤ w j) (pos : 0 < w ⟨k, hk⟩)
    (ok : Signed m (output s w)) :
    ∃ c : Fin n → K, c ⟨0, hn⟩ = 1 ∧ (∀ j, 0 ≤ c j) ∧ Signed m (output s c) := by
  induction k generalizing w with
  | zero => exact normalize s hn nn pos ok
  | succ k ih =>
    rcases (nn ⟨0, hn⟩).eq_or_lt with h0 | h0
    · obtain ⟨M, hM, good⟩ := delay hm ok (lag_output s hn w h0.symm)
      let v := fun j => lag w j + M * w j
      have nv (j : Fin n) : 0 ≤ v j := by
        refine add_nonneg ?_ (mul_nonneg hM (nn j))
        unfold lag
        split
        · apply nn
        · exact le_rfl
      refine ih (by omega) (w := v) nv ?_ ?_
      · refine add_pos_of_pos_of_nonneg ?_ (mul_nonneg hM (nn _))
        unfold lag
        rw [dif_pos hk]
        exact pos
      · change Signed m (fun i => ∑ j, v j * s (i+j.val))
        simpa only [v, output, mul_sum, mul_assoc, add_mul, sum_add_distrib] using good
    · exact normalize s hn nn h0 ok

/-- Two length-m filters have a product of length 2m−1. -/
private def index (i j : Fin m) : Fin (2*m-1) :=
  ⟨i.val+j.val, by omega⟩

private def convolution (a b : Fin m → K) (r : Fin (2*m-1)) : K :=
  ∑ i, ∑ j, if r = index i j then a i * b j else 0

private theorem coeff_nn {a b : Fin m → K} (na : ∀ i, 0 ≤ a i) (nb : ∀ j, 0 ≤ b j)
    (r : Fin (2*m-1)) (i j : Fin m) :
    0 ≤ if r = index i j then a i * b j else 0 := by
  split
  · exact mul_nonneg (na _) (nb _)
  · exact le_rfl

private theorem convolution_nn {a b : Fin m → K} (na : ∀ i, 0 ≤ a i) (nb : ∀ j, 0 ≤ b j)
    (r : Fin (2*m-1)) : 0 ≤ convolution a b r :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => coeff_nn na nb r i j

private theorem convolution_pos {a b : Fin m → K} (na : ∀ i, 0 ≤ a i) (nb : ∀ j, 0 ≤ b j)
    {i j : Fin m} (pa : 0 < a i) (pb : 0 < b j) : 0 < convolution a b (index i j) := by
  let r := index i j
  refine sum_pos' (fun x _ => sum_nonneg fun y _ => coeff_nn na nb r x y)
    ⟨i, mem_univ _, sum_pos' (fun y _ => coeff_nn na nb r i y) ⟨j, mem_univ _, ?_⟩⟩
  rw [if_pos rfl]
  exact mul_pos pa pb

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem convolution_out (a b : Fin m → K) (s : ℕ → K) (k : ℕ) :
    output s (convolution a b) k = ∑ i, ∑ j, a i * b j * s (k + (i.val + j.val)) := by
  simp only [output, convolution, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
  rfl

private theorem convolution_zero {a b : Fin m → K} (na : ∀ i, 0 ≤ a i) (nb : ∀ j, 0 ≤ b j)
    (s : ℕ → K)
    (ua : ∀ r : Fin (2*m-1), ∑ i, a i * s (i.val+r.val) ≤ 0)
    (lb : ∀ r : Fin (2*m-1), 0 ≤ ∑ j, b j * s (j.val+r.val)) :
    ∀ k < m, output s (convolution a b) k = 0 := by
  intro k hk
  rw [convolution_out]
  apply le_antisymm
  · rw [sum_comm]
    apply sum_nonpos
    intro j _
    have h := mul_nonpos_of_nonneg_of_nonpos (nb j) (ua (index ⟨k,hk⟩ j))
    rw [mul_sum] at h
    refine le_trans (le_of_eq ?_) h
    apply sum_congr rfl
    intro i _
    rw [mul_comm (a i), mul_assoc]
    change b j * (a i * s (k + (i.val + j.val))) = b j * (a i * s (i.val + (k + j.val)))
    rw [Nat.add_left_comm k i.val]
  · apply sum_nonneg
    intro i _
    have h := mul_nonneg (na i) (lb (index ⟨k,hk⟩ i))
    rw [mul_sum] at h
    refine le_trans h (le_of_eq ?_)
    apply sum_congr rfl
    intro j _
    rw [mul_assoc]
    change a i * (b j * s (j.val + (k + i.val))) = a i * (b j * s (k + (i.val + j.val)))
    rw [show j.val + (k + i.val) = k + (i.val + j.val) by omega]

private theorem strict_case (s : ℕ → K) (hm : 0 < m) (hn : 0 < n)
    {w : Fin n → K} (nn : ∀ j, 0 ≤ w j)
    {σ : K} (hσ : σ = 1 ∨ σ = -1) (strict : ∀ i < m, 0 < σ * output s w i) :
    ∃ c : Fin n → K, c ⟨0, hn⟩ = 1 ∧ (∀ j, 0 ≤ c j) ∧ Signed m (output s c) := by
  have nz : output s w 0 ≠ 0 := by
    intro eq
    simpa only [eq, mul_zero, lt_self_iff_false] using strict 0 hm
  obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero nz
  have pos : 0 < w j := lt_of_le_of_ne (nn j) (fun h => hj (by rw [← h, zero_mul]))
  exact normalize_at s hm hn j.val j.isLt nn pos ⟨σ,hσ,m,le_rfl,strict,
    fun _ h₁ h₂ => False.elim (not_lt_of_ge h₁ h₂)⟩

/-- Lemma 20, given the alternative for the two strict sign tests. The data may
be supplied as an arbitrary extension of the first 3m−2 entries. -/
theorem filter_of_alternative (m : ℕ) (hm : 2 ≤ m) (s : ℕ → K)
    (alt : ∀ M : Fin m → Fin (2*m-1) → K,
      (∃ c : Fin (2*m-1) → K, (∀ j, 0 ≤ c j) ∧ ∀ i, 0 < ∑ j, c j * M i j) ∨
      ∃ a : Fin m → K, (∀ i, 0 ≤ a i) ∧ (∃ i, 0 < a i) ∧ ∀ j, ∑ i, a i * M i j ≤ 0) :
    ∃ c : Fin (2*m-1) → K, c ⟨0,by omega⟩ = 1 ∧ (∀ j, 0 ≤ c j) ∧
      Signed m (fun i => ∑ j, c j * s (i+j.val)) := by
  have mp : 0 < m := by omega
  have np : 0 < 2*m-1 := by omega
  rcases alt (fun i j => s (i.val+j.val)) with ⟨w,nn,hw⟩ | ⟨a,na,⟨i,pa⟩,ua⟩
  · apply strict_case s mp np nn (σ := 1) (Or.inl rfl)
    intro k hk
    rw [one_mul]
    exact hw ⟨k,hk⟩
  rcases alt (fun i j => -s (i.val+j.val)) with ⟨w,nn,hw⟩ | ⟨b,nb,⟨j,pb⟩,lb⟩
  · apply strict_case s mp np nn (σ := -1) (Or.inr rfl)
    intro k hk
    rw [neg_one_mul]
    change 0 < -(∑ j, w j * s (k + j.val))
    simpa only [mul_neg, sum_neg_distrib] using hw ⟨k,hk⟩
  · have lower (r : Fin (2*m-1)) : 0 ≤ ∑ l, b l * s (l.val + r.val) := by
      simpa only [mul_neg, sum_neg_distrib, neg_nonpos] using lb r
    exact normalize_at s mp np _ (index i j).isLt (convolution_nn na nb)
      (convolution_pos na nb pa pb) (signed_zero (convolution_zero na nb s ua lower))

end SLC.Paper.Signs

