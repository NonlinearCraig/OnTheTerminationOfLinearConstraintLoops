module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Checking `ψ(n) ≤ 1.03883 n` on a finite range, without tables of primes

Generic soundness; the numbers are in `Matveev/PsiTable.lean`.

* **Small `n`** (`small_sound`): `ψ(n) = log lcm(1, …, n)`, and `L^k ≤ 2^u` gives `k log L ≤ u log 2`.
* **Blocks** (`chunk_sound`). Let `A` be a product of small primes (`A ∣ q!`, `q ≤ a`). In a block
  `(a, a + 2^j]` multiply the `n` with `gcd(n, A) = 1` (`blk`). Every prime of the block is among
  them, so `θ(a + 2^j) ≤ θ(a) + log blk`. The state is an integer `U` with `64 θ(a) ≤ U log 2`. Finally
  `ψ(e) ≤ θ(e) + ψ(√e) + ψ(∛e) + ψ(e^{1/5})` (Costa-Pereira, in Mathlib), and `ψ` is monotone.
-/

@[expose] public section

open Finset Real
open Chebyshev (psi theta)

namespace Matveev

namespace PsiFinite

/-- `n` if `gcd(n, A) = 1`, else `1`. -/
def keep (A n : ℕ) : ℕ := bif Nat.beq (Nat.gcd n A) 1 then n else 1

/-- The product of `keep A n` over `n ∈ (a, a + 2^j]`. -/
def blk (A : ℕ) : ℕ → ℕ → ℕ
  | 0, a => keep A (Nat.succ a)
  | j + 1, a => Nat.mul (blk A j a) (blk A j (Nat.add a (Nat.pow 2 j)))

/-- Theta only: the list consists of `(j, u)`, `blk^64 ≤ 2^u`. (The kernel does not accelerate
`Nat.log2`, so powers are compared instead.) -/
def thk (A e U' : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], b, U => and (Nat.beq b e) (Nat.beq U U')
  | t :: r, b, U => and (Nat.ble (Nat.pow (blk A t.1 b) 64) (Nat.pow 2 t.2))
      (thk A e U' r (Nat.add b (Nat.pow 2 t.1)) (Nat.add U t.2))

/-- The inequalities for `ψ` on each block; `K` is the sum of the three integer roots. -/
def ichk (K : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, _ => true
  | t :: r, b, U => and (Nat.ble (Nat.add (Nat.mul (Nat.add U t.2) 6931471808)
      (Nat.mul 664851200000 K)) (Nat.mul 664851200000 (Nat.succ b)))
      (ichk K r (Nat.add b (Nat.pow 2 t.1)) (Nat.add U t.2))

/-- The integer roots of `e`. -/
def roots (a e s t v : ℕ) : Bool :=
  and (and (Nat.blt e (Nat.pow (Nat.succ s) 2)) (and (Nat.blt e (Nat.pow (Nat.succ t) 3))
    (Nat.blt e (Nat.pow (Nat.succ v) 5)))) (and (Nat.ble s a) (and (Nat.ble t a) (Nat.ble v a)))

/-- The state: the bound up to `a`, and a bound for `θ(a)`. -/
def P (a U : ℕ) : Prop := (∀ n ≤ a, psi (n : ℕ) ≤ 1.03883 * n) ∧ 64 * theta (a : ℕ) ≤ U * log 2

lemma one_le_keep (A : ℕ) {n : ℕ} (hn : 0 < n) : 1 ≤ keep A n := by
  unfold keep
  cases Nat.beq (Nat.gcd n A) 1 <;> simp; omega

lemma keep_prime {A q p : ℕ} (hA : A ∣ q.factorial) (hp : p.Prime) (hq : q < p) : keep A p = p := by
  have h : Nat.gcd p A = 1 := by
    refine (Nat.Prime.coprime_iff_not_dvd hp).mpr fun h ↦ ?_
    have := (Nat.Prime.dvd_factorial hp).mp (h.trans hA)
    omega
  simp [keep, h]

lemma blk_eq (A j a : ℕ) : blk A j a = ∏ n ∈ Ioc a (a + 2 ^ j), keep A n := by
  induction j generalizing a with
  | zero =>
    have : Ioc a (a + 2 ^ 0) = {a + 1} := by ext x; simp only [mem_Ioc, mem_singleton]; omega
    rw [this, prod_singleton]
    rfl
  | succ j ih =>
    change blk A j a * blk A j (a + 2 ^ j) = _
    rw [ih, ih, pow_succ, show a + 2 ^ j * 2 = a + 2 ^ j + 2 ^ j by ring,
      prod_Ioc_consecutive _ (Nat.le_add_right _ _) (Nat.le_add_right _ _)]

lemma theta_nat (n : ℕ) : theta n = ∑ p ∈ Ioc 0 n with p.Prime, log p := by
  rw [theta, Nat.floor_natCast]

lemma theta_blk {A q a : ℕ} (hA : A ∣ q.factorial) (hq : q ≤ a) (j : ℕ) :
    theta (a + 2 ^ j : ℕ) ≤ theta a + log (blk A j a) := by
  have h0 : ∀ n ∈ Ioc a (a + 2 ^ j), 1 ≤ keep A n := fun n hn ↦
    one_le_keep A ((Nat.zero_le a).trans_lt (mem_Ioc.mp hn).1)
  rw [theta_nat, theta_nat, blk_eq, sum_filter, sum_filter,
    ← sum_Ioc_consecutive _ (Nat.zero_le a) (Nat.le_add_right a (2 ^ j)), Nat.cast_prod,
    log_prod fun n hn ↦ Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (h0 n hn))]
  refine add_le_add le_rfl (sum_le_sum fun n hn ↦ ?_)
  split_ifs with hp
  · rw [keep_prime hA hp (hq.trans_lt (mem_Ioc.mp hn).1)]
  · exact log_nonneg (by exact_mod_cast h0 n hn)

/-- `Q^k ≤ 2^u` gives `k log Q ≤ u log 2`. -/
lemma mul_log_le {Q k u : ℕ} (hQ : 0 < Q) (h : Q ^ k ≤ 2 ^ u) : (k : ℝ) * log Q ≤ u * log 2 := by
  have hQ' : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  rw [← log_pow, ← log_pow]
  exact log_le_log (pow_pos hQ' k) (by exact_mod_cast h)

lemma blk_pos (A j a : ℕ) : 0 < blk A j a := by
  rw [blk_eq]
  exact prod_pos fun n hn ↦ one_le_keep A ((Nat.zero_le a).trans_lt (mem_Ioc.mp hn).1)

lemma theta_step {A q b U j u : ℕ} (hA : A ∣ q.factorial) (hq : q ≤ b)
    (hU : 64 * theta (b : ℕ) ≤ U * log 2) (h : blk A j b ^ 64 ≤ 2 ^ u) :
    64 * theta (b + 2 ^ j : ℕ) ≤ (U + u : ℕ) * log 2 := by
  have h1 := theta_blk hA hq j
  have h2 := mul_log_le (blk_pos A j b) h
  push_cast at h1 h2 ⊢
  linarith

lemma thk_sound {A q e U' : ℕ} (hA : A ∣ q.factorial) {l : List (ℕ × ℕ)} {b U : ℕ} (hq : q ≤ b)
    (hU : 64 * theta (b : ℕ) ≤ U * log 2) (h : thk A e U' l b U = true) :
    64 * theta (e : ℕ) ≤ U' * log 2 := by
  induction l generalizing b U with
  | nil =>
    simp only [thk, Bool.and_eq_true] at h
    rw [← Nat.eq_of_beq_eq_true h.1, ← Nat.eq_of_beq_eq_true h.2]
    exact hU
  | cons t r ih =>
    simp only [thk, Bool.and_eq_true] at h
    exact ih (hq.trans (Nat.le_add_right b _))
      (theta_step hA hq hU (Nat.le_of_ble_eq_true h.1)) h.2

lemma thk_le {A e U' : ℕ} {l : List (ℕ × ℕ)} {b U : ℕ} (h : thk A e U' l b U = true) : b ≤ e := by
  induction l generalizing b U with
  | nil =>
    simp only [thk, Bool.and_eq_true] at h
    exact (Nat.eq_of_beq_eq_true h.1).le
  | cons t r ih =>
    simp only [thk, Bool.and_eq_true] at h
    exact (Nat.le_add_right b _).trans (ih h.2)

/-- `ψ(x^{1/k}) ≤ 1.03883 s` if `x < (s + 1)^k`. -/
lemma psi_root_le {a s k x : ℕ} (hk : k ≠ 0) (hψ : ∀ n ≤ a, psi (n : ℕ) ≤ 1.03883 * n)
    (hs : s ≤ a) (hx : x < (s + 1) ^ k) : psi ((x : ℝ) ^ ((k : ℝ)⁻¹)) ≤ 1.03883 * s := by
  refine le_trans ?_ (hψ s hs)
  rw [Chebyshev.psi_eq_psi_coe_floor]
  refine Chebyshev.psi_mono (Nat.cast_le.mpr (Nat.lt_succ_iff.mp ?_))
  have hx' : (x : ℝ) < ((s : ℝ) + 1) ^ k := by exact_mod_cast hx
  have h1 : (x : ℝ) ^ ((k : ℝ)⁻¹) < (((s : ℝ) + 1) ^ k) ^ ((k : ℝ)⁻¹) :=
    rpow_lt_rpow (Nat.cast_nonneg x) hx' (by positivity)
  rw [pow_rpow_inv_natCast (by positivity) hk] at h1
  rw [Nat.floor_lt (by positivity)]
  push_cast
  exact h1

/-- **Soundness of one chunk.** -/
theorem chunk_sound {A q a e U U' s t v : ℕ} {l : List (ℕ × ℕ)} (hA : A ∣ q.factorial) (hq : q ≤ a)
    (hP : P a U) (hr : roots a e s t v = true) (h : thk A e U' l a U = true)
    (hi : ichk (s + t + v) l a U = true) : P e U' := by
  simp only [roots, Bool.and_eq_true, Nat.blt] at hr
  obtain ⟨⟨hs, ht, hv⟩, hsa, hta, hva⟩ := hr
  replace hs : e < (s + 1) ^ 2 := Nat.le_of_ble_eq_true hs
  replace ht : e < (t + 1) ^ 3 := Nat.le_of_ble_eq_true ht
  replace hv : e < (v + 1) ^ 5 := Nat.le_of_ble_eq_true hv
  replace hsa := Nat.le_of_ble_eq_true hsa
  replace hta := Nat.le_of_ble_eq_true hta
  replace hva := Nat.le_of_ble_eq_true hva
  have hψ := hP.1
  -- `ψ ≤ θ + 1.03883 (s + t + v)` up to `e`
  have hroot : ∀ x ≤ e, psi (x : ℕ) ≤ theta (x : ℕ) + 1.03883 * (s + t + v) := fun x hx ↦ by
    have h1 := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi (x : ℝ)
    have h2 := psi_root_le two_ne_zero hψ hsa (hx.trans_lt hs)
    have h3 := psi_root_le three_ne_zero hψ hta (hx.trans_lt ht)
    have h5 := psi_root_le (k := 5) (by norm_num) hψ hva (hx.trans_lt hv)
    push_cast at h2 h3 h5
    linarith
  refine ⟨?_, thk_sound hA hq hP.2 h⟩
  -- walk along the list
  have key : ∀ (l : List (ℕ × ℕ)) (b U : ℕ), q ≤ b → (∀ n ≤ b, psi (n : ℕ) ≤ 1.03883 * n) →
      64 * theta (b : ℕ) ≤ U * log 2 → thk A e U' l b U = true →
      ichk (s + t + v) l b U = true → ∀ n ≤ e, psi (n : ℕ) ≤ 1.03883 * n := by
    intro l
    induction l with
    | nil =>
      intro b U _ hb _ h _ n hn
      simp only [thk, Bool.and_eq_true] at h
      exact hb n (hn.trans (Nat.eq_of_beq_eq_true h.1).ge)
    | cons c r ih =>
      intro b U hqb hb hU h hi
      simp only [thk, Bool.and_eq_true] at h
      simp only [ichk, Bool.and_eq_true] at hi
      have hU' := theta_step hA hqb hU (Nat.le_of_ble_eq_true h.1)
      have hle : b + 2 ^ c.1 ≤ e := thk_le h.2
      refine ih (b + 2 ^ c.1) (U + c.2) (hqb.trans (Nat.le_add_right b _)) (fun n hn ↦ ?_) hU'
        h.2 hi.2
      rcases le_or_gt n b with hnb | hnb
      · exact hb n hnb
      · have h1 : (U + c.2) * 6931471808 + 664851200000 * (s + t + v) ≤ 664851200000 * (b + 1) :=
          Nat.le_of_ble_eq_true hi.1
        have h1' : ((U + c.2 : ℕ) : ℝ) * 6931471808 + 664851200000 * ((s : ℝ) + t + v) ≤
            664851200000 * ((b : ℝ) + 1) := by exact_mod_cast h1
        have h2 : psi (n : ℕ) ≤ psi (b + 2 ^ c.1 : ℕ) :=
          Chebyshev.psi_mono (Nat.cast_le.mpr hn)
        have h3 := hroot _ hle
        have h4 : ((U + c.2 : ℕ) : ℝ) * log 2 ≤ (U + c.2 : ℕ) * 0.6931471808 :=
          mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg _)
        have h5 : (b : ℝ) + 1 ≤ n := by exact_mod_cast hnb
        linarith
  exact key l a U hq hψ hP.2 h hi

/-! ### Small `n` -/

/-- The exponent used for `n`. -/
def kk (n : ℕ) : ℕ := bif Nat.beq n 113 then 512 else 8

/-- `L` is a multiple of `lcm(1, …, n)`; check `n + 1, …, n + f`. -/
def small : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, n, L => and (Nat.ble (Nat.pow (Nat.lcm L (Nat.succ n)) (kk (Nat.succ n)))
      (Nat.pow 2 (Nat.div (Nat.mul (Nat.mul (kk (Nat.succ n)) 10388300000) (Nat.succ n))
        6931471808))) (small f (Nat.succ n) (Nat.lcm L (Nat.succ n)))

lemma kk_pos (n : ℕ) : 0 < kk n := by
  unfold kk
  cases Nat.beq n 113 <;> simp

lemma small_sound {f n L : ℕ} (hL : 0 < L) (hd : Nat.lcmUpto n ∣ L)
    (hn : ∀ m ≤ n, psi (m : ℕ) ≤ 1.03883 * m) (h : small f n L = true) :
    ∀ m ≤ n + f, psi (m : ℕ) ≤ 1.03883 * m := by
  induction f generalizing n L with
  | zero => simpa using hn
  | succ f ih =>
    simp only [small, Bool.and_eq_true] at h
    have hL' : 0 < Nat.lcm L (n + 1) := Nat.lcm_pos hL (Nat.succ_pos n)
    have hd' : Nat.lcmUpto (n + 1) ∣ Nat.lcm L (n + 1) := by
      refine Finset.lcm_dvd fun i hi ↦ ?_
      obtain ⟨hi1, hi2⟩ := mem_Icc.mp hi
      rcases Nat.lt_or_ge i (n + 1) with hlt | hge
      · have : i ∣ Nat.lcmUpto n :=
          Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hi1, Nat.lt_succ_iff.mp hlt⟩)
        exact (this.trans hd).trans (Nat.dvd_lcm_left _ _)
      · have : i = n + 1 := le_antisymm hi2 hge
        exact this ▸ Nat.dvd_lcm_right _ _
    have hnew : ∀ m ≤ n + 1, psi (m : ℕ) ≤ 1.03883 * m := by
      intro m hm
      rcases Nat.lt_or_ge m (n + 1) with hlt | hge
      · exact hn m (Nat.lt_succ_iff.mp hlt)
      · have hmn : m = n + 1 := le_antisymm hm hge
        subst hmn
        have h1 := Nat.le_of_ble_eq_true h.1
        have hk : (0 : ℝ) < kk (n + 1) := Nat.cast_pos.mpr (kk_pos _)
        have h2 := mul_log_le (k := kk (n + 1)) hL' h1
        have h3 : psi ((n + 1 : ℕ) : ℝ) ≤ log (Nat.lcm L (n + 1) : ℕ) := by
          rw [Chebyshev.psi_eq_log_lcmUpto]
          exact log_le_log (Nat.cast_pos.mpr (Nat.lcmUpto_pos _))
            (Nat.cast_le.mpr (Nat.le_of_dvd hL' hd'))
        set u := kk (n + 1) * 10388300000 * (n + 1) / 6931471808 with hu
        have h0 : u * 6931471808 ≤ kk (n + 1) * 10388300000 * (n + 1) := Nat.div_mul_le_self _ _
        have h1' : (u : ℝ) * 6931471808 ≤ kk (n + 1) * 10388300000 * ((n + 1 : ℕ) : ℝ) := by
          exact_mod_cast h0
        have h2 : (kk (n + 1) : ℝ) * log (Nat.lcm L (n + 1) : ℕ) ≤ u * log 2 := h2
        have h4 : (u : ℝ) * log 2 ≤ u * 0.6931471808 :=
          mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg _)
        have h5 : (kk (n + 1) : ℝ) * psi ((n + 1 : ℕ) : ℝ) ≤
            kk (n + 1) * (1.03883 * ((n + 1 : ℕ) : ℝ)) := by
          have h6 := mul_le_mul_of_nonneg_left h3 hk.le
          linarith
        exact le_of_mul_le_mul_left h5 hk
    have := ih hL' hd' hnew h.2
    rwa [show n + 1 + f = n + (f + 1) by ring] at this

end PsiFinite

end Matveev
