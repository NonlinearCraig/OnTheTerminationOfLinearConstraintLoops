import SLC.Paper.IntegerLiftShift

/-!
# Finite blocks of primitive recurrences

The triangular construction realizes a scalar multiple of any block.
Modulo a prime, use the leading term *after* reduction. Lifting residuals
multiplies moduli, including prime powers. Lifting once more with the
integral leading coefficient gives exact equality without Smith form.
-/

namespace SLC.IntegerLift
open Polynomial Finset

variable {R : Type} [CommRing R] {p : R[X]}

def spike (s : ℕ) (y : R) : Stream R := fun j => if j = s then y else 0

private theorem spike_at (hp : p ≠ 0) (k : ℕ) (y : R) :
    act p (spike (k+p.natDegree) y) k = p.leadingCoeff * y := by
  rw [act_sum,sum_eq_single_of_mem _ (natDegree_mem_support_of_nonzero hp)]
  · simp [spike]
  · intro i _ hi
    simp [spike,hi]

private theorem spike_before (p : R[X]) (k : ℕ) (y : R) {i : ℕ} (hi : i < k) :
    act p (spike (k+p.natDegree) y) i = 0 := by
  rw [act_sum]
  apply sum_eq_zero
  intro j hj
  have := le_natDegree_of_mem_supp j hj
  simp [spike,show i+j ≠ k+p.natDegree by omega]

theorem scaled_block (hp : p ≠ 0) (k : ℕ) (b : Stream R) :
    ∃ x : Stream R, ∀ i < k, act p x i = p.leadingCoeff ^ k * b i := by
  induction k with
  | zero => exact ⟨0,fun i hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ k ih =>
    obtain ⟨x,hx⟩ := ih
    let a := p.leadingCoeff
    let y := a^k * b k - act p x k
    refine ⟨a • x + spike (k+p.natDegree) y,fun i hi => ?_⟩
    rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,pow_succ',mul_assoc]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h|h
    · rw [spike_before p k y h,add_zero,hx i h]
    · subst i
      rw [spike_at hp,← mul_add]
      dsimp [y,a]
      rw [add_sub_cancel]

theorem unit_block (hp : p ≠ 0) (h : IsUnit p.leadingCoeff) (k : ℕ) (b : Stream R) :
    ∃ x : Stream R, ∀ i < k, act p x i = b i := by
  obtain ⟨c,hc⟩ := (h.pow k).exists_right_inv
  obtain ⟨x,hx⟩ := scaled_block hp k (fun i => c*b i)
  exact ⟨x,fun i hi => by rw [hx i hi,← mul_assoc,hc,one_mul]⟩

def ModBlocks (p : ℤ[X]) (m : ℕ) : Prop :=
  ∀ k (b : Stream ℤ), ∃ x : Stream ℤ, ∀ i < k, (m : ℤ) ∣ b i - act p x i

variable {P : ℤ[X]} {q m : ℕ}

theorem primitive_reduction (h : P.IsPrimitive) (hq : Nat.Prime q) :
    P.map (Int.castRingHom (ZMod q)) ≠ 0 := by
  intro e
  have d : C (q : ℤ) ∣ P := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have a := congrArg (fun f : (ZMod q)[X] => f.coeff i) e
    simpa using a
  have hu := Int.isUnit_iff.mp (isPrimitive_iff_isUnit_of_C_dvd.mp h _ d)
  have := hq.two_le
  omega

private theorem unit_mod_prime (hq : Nat.Prime q) {z : ZMod q} (hz : z ≠ 0) : IsUnit z := by
  haveI : NeZero q := ⟨hq.ne_zero⟩
  have v := (ZMod.val_ne_zero z).mpr hz
  have u := ZMod.val_lt z
  have d : ¬ q ∣ z.val := fun h => Nat.not_le_of_gt u (Nat.le_of_dvd (by omega) h)
  simpa using (ZMod.isUnit_iff_coprime z.val q).mpr
    (Nat.coprime_comm.mp (hq.coprime_iff_not_dvd.mpr d))

theorem mod_prime (h : P.IsPrimitive) (hq : Nat.Prime q) : ModBlocks P q := by
  intro k b
  let f := Int.castRingHom (ZMod q)
  have nz := primitive_reduction h hq
  obtain ⟨x,hx⟩ := unit_block nz (unit_mod_prime hq (leadingCoeff_ne_zero.mpr nz)) k (f ∘ b)
  let y : Stream ℤ := fun i => (x i).cast
  have eq : f ∘ y = x := by funext i; exact ZMod.intCast_zmod_cast (x i)
  refine ⟨y,fun i hi => ?_⟩
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
  change f (act P y i) = f (b i)
  rw [← act_map,eq]
  exact hx i hi

theorem ModBlocks.mul (hq : ModBlocks P q) (hm : ModBlocks P m) :
    ModBlocks P (q*m) := by
  intro k b
  obtain ⟨x,hx⟩ := hq k b
  let r := fun i => (b i - act P x i)/(q : ℤ)
  obtain ⟨y,hy⟩ := hm k r
  refine ⟨x + (q : ℤ) • y,fun i hi => ?_⟩
  rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_mul,← sub_sub]
  have e : (q : ℤ) * r i = b i - act P x i := Int.mul_ediv_cancel' (hx i hi)
  rw [← e,← mul_sub]
  exact mul_dvd_mul_left _ (hy i hi)

theorem mod_prime_power (h : P.IsPrimitive) (hq : Nat.Prime q) (e : ℕ) :
    ModBlocks P (q^e) := by
  induction e with
  | zero => exact fun k b => ⟨0,fun i _ => one_dvd _⟩
  | succ e ih => rw [pow_succ]; exact ih.mul (mod_prime h hq)

theorem mod_all (h : P.IsPrimitive) (hm : 0 < m) : ModBlocks P m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases e : m = 1
    · subst m
      exact fun k b => ⟨0,fun i _ => one_dvd _⟩
    obtain ⟨q,hq,a,rfl⟩ := Nat.exists_prime_and_dvd e
    have ha : 0 < a := Nat.pos_of_ne_zero (by intro e; simp [e] at hm)
    have lt : a < q*a := by
      simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt ha
    exact (mod_prime h hq).mul (ih a lt ha)

theorem primitive_block (h : P.IsPrimitive) (k : ℕ) (b : Stream ℤ) :
    ∃ x : Stream ℤ, ∀ i < k, act P x i = b i := by
  let c := P.leadingCoeff ^ k
  have hc : 0 < c.natAbs := Int.natAbs_pos.mpr (pow_ne_zero _ (leadingCoeff_ne_zero.mpr h.ne_zero))
  obtain ⟨x,hx⟩ := mod_all h hc k b
  obtain ⟨y,hy⟩ := scaled_block h.ne_zero k (fun i => (b i - act P x i)/c)
  refine ⟨x+y,fun i hi => ?_⟩
  have d := Int.natAbs_dvd.mp (hx i hi)
  rw [map_add,Pi.add_apply,hy i hi,Int.mul_ediv_cancel' d,add_sub_cancel]

end SLC.IntegerLift
