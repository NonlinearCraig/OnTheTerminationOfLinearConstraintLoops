import SLC.Source
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Late signals force large rational numerators

A single natural constant suffices to turn a proposed bit bound into
a computable cutoff time. No computability of the real parameters is needed.
-/

namespace SLC.Restarts

private theorem large_cutoff {b δ : ℝ} (hb : 1 < b) (hd : 0 < δ) :
    ∃ C : ℕ, ∀ k t : ℕ, (2^k+1)*C ≤ t → ((2^k+1 : ℕ) : ℝ) ≤ b^t * δ := by
  have pos := mul_pos (sub_pos.mpr hb) hd
  obtain ⟨C,hC⟩ := exists_nat_gt (1 / ((b-1)*δ))
  have big := (div_lt_iff₀ pos).mp hC
  refine ⟨C,fun k t ht => ?_⟩
  have lin : (t:ℝ) * (b-1) ≤ b^t :=
    (le_add_of_nonneg_left zero_le_one).trans
      (one_add_mul_sub_le_pow ((neg_le_self zero_le_one).trans hb.le) t)
  calc
    _ ≤ ((2^k+1 : ℕ) : ℝ) * (C * ((b-1)*δ)) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) big.le
    _ = (((2^k+1)*C : ℕ) : ℝ) * ((b-1)*δ) := by rw [Nat.cast_mul,mul_assoc]
    _ ≤ (t:ℝ) * ((b-1)*δ) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) pos.le
    _ = _ := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right lin hd.le

private theorem numerator_bound (q : ℚ) : |(q:ℝ)| ≤ (q.num.natAbs:ℝ) := by
  have h : |q| ≤ (q.num.natAbs:ℚ) := by
    have one : (1:ℚ) ≤ q.den := by exact_mod_cast Rat.den_pos q
    calc
      _ ≤ (q.den:ℚ) * |q| := le_mul_of_one_le_left (abs_nonneg _) one
      _ = |(q.num:ℚ)| := by
        have e := congrArg abs (Rat.den_mul_eq_num q)
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at e
        exact e
      _ = _ := by rw [← Int.cast_abs,← Nat.cast_natAbs]
  exact_mod_cast h

theorem large_signal {O : ℕ → ℕ → Prop}
    (late : ∀ f : ℕ → ℕ, Computable f → ∃ p, Source.SomeDivergence p ∧ ∃ t ≥ f p, O p t)
    {b δ : ℝ} (hb : 1 < b) (hd : 0 < δ) (g : ℕ → ℕ) (hg : Computable g) :
    ∃ p, Source.SomeDivergence p ∧ ∀ q : ℚ,
      (∀ t, O p t → b^t*δ ≤ |(q:ℝ)|+1) → g p < q.num.natAbs.log2+1 := by
  obtain ⟨C,hC⟩ := large_cutoff hb hd
  have pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have cutoff : Primrec fun k : ℕ => (2^k+1)*C :=
    Primrec.nat_mul.comp
      (Primrec.nat_add.comp (pow.comp (Primrec.const 2) Primrec.id) (Primrec.const 1))
      (Primrec.const C)
  obtain ⟨p,div,t,ht,hit⟩ := late _ (cutoff.to_comp.comp hg)
  refine ⟨p,div,fun q bound => ?_⟩
  have e := ((hC (g p) t ht).trans (bound t hit)).trans
    (add_le_add_left (numerator_bound q) 1)
  have h : 2^(g p) + 1 ≤ q.num.natAbs + 1 := by exact_mod_cast e
  by_contra! small
  exact (not_lt_of_ge (Nat.le_of_succ_le_succ h))
    (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) small))

end SLC.Restarts
