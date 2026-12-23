import SLC.Paper.IntegerLiftTime

/-!
# Quantitative central slacks for the finite-time test

It suffices to bound the horizon and relative supported-row mass of each
nonnegative polynomial kernel witness. The proof works directly with
the unnormalized witnesses, summing over all alignments of a row.
-/

namespace SLC.IntegerLift
open Chain Slacks Dual Finset

variable {n r : ℕ} {I : Type} [Fintype I]
    (A B : I → (Fin n → ℚ) →ₗ[ℚ] ℚ) (c : I → ℚ)
    {H D K : ℕ}

/-- The mass condition is invariant under a common positive rescaling. -/
def KernelBounds (D K : ℕ) : Prop :=
  ∀ i, Supported A B i → ∃ (d : ℕ) (u : ℕ → I → ℚ), d ≤ D ∧ Kernel A B d u ∧
    0 < (∑ j ∈ range (d+1), ∑ k, u j k) ∧
    (∑ j ∈ range (d+1), ∑ k, u j k) ≤ (K : ℚ) * ∑ j ∈ range (d+1), u j i

def slackCap (D K H : ℕ) := (D+1)*H*K

theorem central_estimate (hc : ∀ i, -(H : ℚ) ≤ c i) (hk : KernelBounds A B D K)
    (x : ℕ → Fin n → ℚ) (ℓ : ℕ) (hx : ∀ t < ℓ, Edge A B c (x t) (x (t+1)))
    (t : ℕ) (left : D ≤ t) (right : t+D < ℓ) (i : I) (hi : Supported A B i) :
    0 ≤ slack A B c x t i ∧ slack A B c x t i ≤ (slackCap D K H : ℚ) := by
  have sn : 0 ≤ slack A B c x t i := sub_nonneg.mpr (hx t (by omega) i)
  refine ⟨sn,?_⟩
  obtain ⟨d,u,hd,h,hpos,hm⟩ := hk i hi
  let mass := ∑ j ∈ range (d+1), ∑ k, u j k
  have low : mass * (-(H : ℚ)) ≤ ∑ j ∈ range (d+1), ∑ k, u j k * c k := by
    simp only [mass,sum_mul]
    apply sum_le_sum
    intro j hj
    exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hc k)
      (h.1 j (Nat.le_of_lt_succ (mem_range.mp hj)) k)
  have up : -(∑ j ∈ range (d+1), ∑ k, u j k * c k) ≤ mass * H := by
    simpa using neg_le_neg low
  have term (j : ℕ) (hj : j ∈ range (d+1)) :
      u j i * slack A B c x t i ≤ mass * H := by
    have le := Nat.le_of_lt_succ (mem_range.mp hj)
    rcases (h.1 j le i).eq_or_lt with z|p
    · rw [← z,zero_mul]
      exact mul_nonneg hpos.le (Nat.cast_nonneg _)
    have w := window A B c h le p (fun l => x (t-j+l))
      (fun l hl => by simpa only [← Nat.add_assoc] using hx (t-j+l) (by omega))
    have b := ((le_div_iff₀ p).mp w).trans up
    rw [mul_comm]
    simpa only [slack,← Nat.add_assoc,Nat.sub_add_cancel (show j ≤ t by omega)] using b
  have z : (∑ j ∈ range (d+1), u j i) * slack A B c x t i ≤
      ((D+1 : ℕ) : ℚ) * (mass * H) := by
    rw [sum_mul]
    refine (sum_le_sum term).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hd)
      (mul_nonneg hpos.le (Nat.cast_nonneg _))
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ ≤ ((K : ℚ) * ∑ j ∈ range (d+1), u j i) * slack A B c x t i :=
      mul_le_mul_of_nonneg_right hm sn
    _ ≤ (K : ℚ) * (((D+1 : ℕ) : ℚ) * (mass * H)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left z (Nat.cast_nonneg _)
    _ = _ := by simp only [slackCap,Nat.cast_mul,mass]; ring

variable (P : Rows n r)

def overQ (a : Vec n) : (Fin n → ℚ) →ₗ[ℚ] ℚ where
  toFun x := ∑ j, (a j : ℚ) * x j
  map_add' _ _ := by simp [mul_add,sum_add_distrib]
  map_smul' z x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _

private theorem embedQ (i : Fin r) (x y : Vec n) :
    overQ (P.A i) (castVec x) + overQ (P.B i) (castVec y) = (P.lhs i (x,y) : ℚ) := by
  rw [P.lhs_eq]
  simp [overQ,castVec]

private theorem edgeQ (x y : Vec n) :
    Edge (overQ ∘ P.A) (overQ ∘ P.B) (fun i => (P.rhs i : ℚ)) (castVec x) (castVec y) ↔
      P.Step x y := by
  simp only [Edge,Function.comp_apply,embedQ,Int.cast_le,Rows.Step]

theorem quantitative_trim (hc : ∀ i, -(H : ℤ) ≤ P.rhs i)
    (hk : KernelBounds (overQ ∘ P.A) (overQ ∘ P.B) D K) :
    CentralBounds P D (slackCap D K H) := by
  classical
  let A := overQ ∘ P.A
  let B := overQ ∘ P.B
  let c := fun i => (P.rhs i : ℚ)
  let J := {i // Supported A B i}
  letI : Fintype J := by unfold J; infer_instance
  let s := Fintype.card J
  let e : Fin s ≃ J := (Fintype.equivFin J).symm
  let p : Fin s → Fin r := fun j => (e j).val
  refine ⟨s,p,fun i j g => e.injective (Subtype.ext g),?_,?_⟩
  · rintro k ⟨_,x,_,hx⟩
    have hc' : ∀ i, -(H : ℚ) ≤ c i := by intro i; unfold c; exact_mod_cast hc i
    have q := central_estimate A B c hc' hk (fun t => castVec (x t)) (k+D+D)
      (fun t ht => (edgeQ P _ _).mpr (hx t ht))
    refine ⟨fun t => x (D+t),fun t ht j => ?_⟩
    have a := q (D+t) (by omega) (by omega) (p j) (e j).property
    simp only [slack,A,B,c,Function.comp_apply,embedQ] at a
    rw [sub_eq]
    simp only [Function.comp_apply,← Nat.add_assoc]
    have z : 0 ≤ P.lhs (p j) (x (D+t),x (D+t+1)) - P.rhs (p j) ∧
        P.lhs (p j) (x (D+t),x (D+t+1)) - P.rhs (p j) ≤ (slackCap D K H : ℤ) := by
      exact_mod_cast a
    omega
  · rintro k ⟨x,hx⟩
    have g : ∀ t < k, ∀ i, Supported A B i →
        c i ≤ A i (castVec (x t)) + B i (castVec (x (t+1))) := by
      intro t ht i hi
      obtain ⟨j,e'⟩ := e.surjective (⟨i,hi⟩ : J)
      have eq : p j = i := congrArg Subtype.val e'
      have a := (hx t ht j).1
      rw [sub_eq,Function.comp_apply,eq] at a
      simp only [A,B,c,Function.comp_apply,embedQ,Int.cast_le]
      exact a
    obtain ⟨z,hz⟩ := extend_integer A B c k x g
    exact ⟨_,z,rfl,fun t ht => (edgeQ P _ _).mp (hz t ht)⟩

def runtimeExponent (n L W : ℕ) := exponent n L (2*W+L+2)

theorem runtimeExponent_affine (n L W : ℕ) :
    runtimeExponent n L W =
      (((n+(n+1)*n+3)*n*n) + (2*n*(n+1)+1))*L +
      (2*(2*n*(n+1)+1))*W + runtimeExponent n 0 0 := by
  unfold runtimeExponent
  rw [exponent_affine n L (2*W+L+2),exponent_affine n 0 (2*0+0+2)]
  ring

private theorem slack_bits (L W : ℕ) :
    2^W ≤ 2^(2*W+L+2) ∧ slackCap (2^W) (2^W) (2^L) + 1 ≤ 2^(2*W+L+2) := by
  have up : 2^W ≤ (2 : ℕ)^(2*W+L+2) := Nat.pow_le_pow_right (by decide) (by omega)
  have pos : 0 < (2 : ℕ)^W := Nat.pow_pos (by decide)
  have a : 2^W + 1 ≤ (2 : ℕ)^(W+1) := by rw [pow_succ]; omega
  have d := Nat.mul_le_mul_right (2^W) (Nat.mul_le_mul_right (2^L) a)
  rw [← pow_add,← pow_add,show W+1+L+W = 2*W+L+1 by omega] at d
  refine ⟨up,?_⟩
  have h : 0 < (2 : ℕ)^(2*W+L+1) := Nat.pow_pos (by decide)
  rw [slackCap,pow_succ 2 (2*W+L+1)]
  omega

def scaleCheck (L W : ℕ) : Bool :=
  runtimeCheck P L (2^W) (slackCap (2^W) (2^W) (2^L))

/-- One quantitative hypothesis, bounding the polynomial survival
witnesses, suffices for a finite Boolean decision procedure and the
explicit exponential time cutoff. -/
theorem quantitative_time {L W : ℕ} (bits : InputBits P L)
    (hc : ∀ i, -((2 : ℤ)^L) ≤ P.rhs i)
    (hk : KernelBounds (overQ ∘ P.A) (overQ ∘ P.B) (2^W) (2^W)) :
    (scaleCheck P L W = true ↔ FiniteRuntime P) ∧
    (FiniteRuntime P → ∀ k, Length P k → k < 2^(runtimeExponent n L W)) := by
  have h := quantitative_trim P (H := 2^L) (by simpa using hc) hk
  obtain ⟨d,u⟩ := slack_bits L W
  exact ⟨runtimeCheck_iff P bits h, fun f k g =>
    (uniform_bound P bits h f k g).trans_le (bound_bits d u)⟩

end SLC.IntegerLift
