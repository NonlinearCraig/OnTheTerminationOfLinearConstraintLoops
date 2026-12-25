module

public import Matveev.Induction17

/-!
# Division of the argument ([M] §18): parameters

Blueprint M6c5. In (18.1) we extrapolate from the nodes `𝒳_{s,n}` to the half-integers `x/2`
(`x ∈ 𝒳_{s+1,0}`). We use the radius `R' = R_{s,n}/2` (see `m6c.md`: with [M]'s `R_{s,n}` the
polynomial bound of Lemma 15.1 can fail narrowly). Since `|𝒳_{s,n}|/2 ≤ |𝒳_{s,n−1}|`, we get
`R' ≤ R_{s,n−1}`, so `R'` satisfies the radius condition (`Valid.polyOK_half`).
-/

@[expose] public section

open Real Finset

namespace Matveev

namespace MData

variable {P : MData}

/-- `R_{s,n}/2 ≤ R_{s,n−1}`. -/
lemma Valid.R_half_le (hP : P.Valid) (s : ℕ) : P.R s P.n / 2 ≤ P.R s (P.n - 1) := by
  have hn := hP.hn
  have hc1 := card_Xset_nat (P := P) s P.n
  have hc2 := card_Xset_nat (P := P) s (P.n - 1)
  have h1 : P.n ≠ 0 := by omega
  have h2 : P.n - 1 ≠ 0 := by omega
  simp only [h1, h2, ↓reduceIte] at hc1 hc2
  rw [show P.n - 1 + 1 = P.n by omega] at hc2
  have hcard : ((P.Xset s P.n).card : ℝ) / 2 ≤ (P.Xset s (P.n - 1)).card := by
    rw [hc1, hc2]; push_cast
    rw [show P.n + 1 = P.n + 1 from rfl, pow_succ]
    have : (0 : ℝ) ≤ 2 ^ P.n * P.X s := by positivity
    linarith
  have hL : 0 < P.L := by
    have : 1 ≤ P.L := by unfold L; rw [le_div_iff₀ hP.c1_pos]; linarith [hP.c1_le_mu]
    linarith
  have hη : 0 < P.eta := by unfold eta etaP; positivity
  unfold R
  have hk : 0 ≤ 2 ^ s * P.eta * ((P.T s : ℝ) + 1) / P.L := by positivity
  calc 2 ^ s * P.eta * ((P.Xset s P.n).card) * ((P.T s : ℝ) + 1) / P.L / 2
      = ((P.Xset s P.n).card / 2) * (2 ^ s * P.eta * ((P.T s : ℝ) + 1) / P.L) := by ring
    _ ≤ (P.Xset s (P.n - 1)).card * (2 ^ s * P.eta * ((P.T s : ℝ) + 1) / P.L) :=
        mul_le_mul_of_nonneg_right hcard hk
    _ = 2 ^ s * P.eta * ((P.Xset s (P.n - 1)).card) * ((P.T s : ℝ) + 1) / P.L := by ring

/-- **The radius `R_{s,n}/2` satisfies the condition of Lemma 15.1.** -/
lemma Valid.polyOK_half (hP : P.Valid) {s : ℕ} (hs : s ≤ P.S) : P.PolyOK s (P.R s P.n / 2) :=
  (hP.polyOK_R hs (by have := hP.hn; omega)).mono (hP.R_half_le s) hP.one_le_H


/-- `T_{s+1} = ⌊T_s/2⌋`, so `T_s + 1 ≤ 2(T_{s+1} + 1)`. -/
lemma T_succ_add_one (s : ℕ) : ((P.T s : ℝ) + 1) ≤ 2 * ((P.T (s + 1) : ℝ) + 1) := by
  have e : P.T (s + 1) = P.T s / 2 := by
    unfold T; rw [pow_succ, Nat.div_div_eq_div_mul]
  have h : P.T s ≤ 2 * P.T (s + 1) + 1 := by rw [e]; omega
  have : (P.T s : ℝ) ≤ 2 * P.T (s + 1) + 1 := by exact_mod_cast h
  linarith

/-- `X_{s+1} ≤ 2X_s`. -/
lemma Valid.X_succ_le (hP : P.Valid) (s : ℕ) : P.X (s + 1) ≤ 2 * P.X s := by
  have hT := T_succ_add_one (P := P) s
  have hDG : 0 ≤ 2 * P.D * P.G := by have := hP.G_pos; have := hP.hD; positivity
  have h1 : (0 : ℝ) < (P.T s : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (P.T (s + 1) : ℝ) + 1 := by positivity
  unfold X
  rw [Nat.ceil_le]
  push_cast
  have hc := Nat.le_ceil (2 * P.D * P.G / ((P.T s : ℝ) + 1))
  calc 2 * P.D * P.G / ((P.T (s + 1) : ℝ) + 1)
      ≤ 2 * P.D * P.G / (((P.T s : ℝ) + 1) / 2) := by
        apply div_le_div_of_nonneg_left hDG (by positivity); linarith
    _ = 2 * (2 * P.D * P.G / ((P.T s : ℝ) + 1)) := by field_simp
    _ ≤ 2 * (⌈2 * P.D * P.G / ((P.T s : ℝ) + 1)⌉₊ : ℝ) := by gcongr

/-- `M_{s+1} = M_{s,n} − T_s` and `M_{s+1,0} = M_{s+1}`. -/
lemma Mnu_succ_zero (s : ℕ) : P.Mnu (s + 1) 0 = P.Mnu s P.n - P.T s := by
  unfold Mnu; rw [M_succ]; push_cast; ring

/-- `|x| < |𝒳_{s,n}|` for `x ∈ 𝒳_{s+1,0}`: so `|x/2| ≤ |𝒳_{s,n}|/2`. -/
lemma Valid.abs_lt_card_half (hP : P.Valid) (s : ℕ) {x : ℤ} (hx : x ∈ P.Xset (s + 1) 0) :
    |(x : ℝ)| ≤ (P.Xset s P.n).card := by
  have hn := hP.hn
  have hc := card_Xset_nat (P := P) s P.n
  simp only [show P.n ≠ 0 by omega, ↓reduceIte] at hc
  simp only [Xset, ↓reduceIte, Nat.add_one_ne_zero, mem_image, mem_Icc] at hx
  obtain ⟨k, ⟨hk1, hk2⟩, rfl⟩ := hx
  have hX := hP.X_succ_le s
  have h2 : (4 : ℕ) ≤ 2 ^ (P.n + 1) := by
    calc (4 : ℕ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (P.n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hb : |2 * k + 1| ≤ ((P.Xset s P.n).card : ℤ) := by
    rw [hc]
    have : (4 * P.X s : ℕ) ≤ 2 ^ (P.n + 1) * P.X s := Nat.mul_le_mul_right _ h2
    have h3 : ((2 * P.X (s + 1) : ℕ) : ℤ) ≤ ((4 * P.X s : ℕ) : ℤ) := by exact_mod_cast (by omega)
    push_cast at h3 this ⊢
    rw [abs_le]
    constructor <;> nlinarith
  exact_mod_cast hb


/-- `|x| ≤ 4X_s` for `x ∈ 𝒳_{s+1,0}`. -/
lemma Valid.abs_le_four_X (hP : P.Valid) (s : ℕ) {x : ℤ} (hx : x ∈ P.Xset (s + 1) 0) :
    |(x : ℝ)| ≤ 4 * P.X s := by
  simp only [Xset, ↓reduceIte, Nat.add_one_ne_zero, mem_image, mem_Icc] at hx
  obtain ⟨k, ⟨hk1, hk2⟩, rfl⟩ := hx
  have hX := hP.X_succ_le s
  have h3 : ((P.X (s + 1) : ℕ) : ℤ) ≤ 2 * (P.X s : ℤ) := by exact_mod_cast hX
  have hb : |2 * k + 1| ≤ 4 * (P.X s : ℤ) := by
    rw [abs_le]; constructor <;> linarith
  exact_mod_cast hb

end MData

end Matveev
