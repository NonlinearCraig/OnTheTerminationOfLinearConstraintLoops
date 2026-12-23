import SLC.Concise.HeightMatrix

/-!
# A polynomial annihilator gives a norm bound

The induction counts roots with multiplicities. The final exponent is
linear in the degree, regardless of Jordan block sizes.
-/

namespace SLC.PeriodHeight

open Matrix Polynomial

variable {s n : ℕ} {D : Matrix (Fin n) (Fin n) ℂ} {A E K : ℝ} {x e : ℕ → Fin n → ℂ}

theorem annihilator (hs : 0 < s) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hd : ∀ i j, ‖D i j‖ ≤ A)
    (r : Multiset ℂ) (gap : ∀ z ∈ r, Gap s K z)
    (size : ∀ z ∈ r, ‖z‖ ≤ n * A)
    (hE : 0 ≤ E) (he : ∀ t i, ‖e t i‖ ≤ E)
    (per : ∀ t, x (t+s) = x t)
    (rec : ∀ t, x (t+1) = D *ᵥ x t + e t)
    (kill : ∀ t, (aeval D (factors r)) *ᵥ x t = 0)
    (t : ℕ) (i : Fin n) :
    ‖x t i‖ ≤ E * (1 + K * (n * A + n * A + 1))^r.card := by
  induction r using Multiset.induction_on generalizing x e E t i with
  | empty =>
    have h := kill t
    simp [factors] at h
    simp [h,hE]
  | @cons z r ih =>
    let y := fun l => remove D z (x l)
    let f := fun l => remove D z (e l)
    let B := 1 + K * (n * A + n * A + 1)
    have hN : 0 ≤ (n:ℝ) * A := mul_nonneg (Nat.cast_nonneg _) hA
    have hB : 1 ≤ B := le_add_of_nonneg_right
      (mul_nonneg hK (add_nonneg (add_nonneg hN hN) zero_le_one))
    have hR : E ≤ E * B^r.card := le_mul_of_one_le_right hE (one_le_pow₀ hB)
    have hF : 0 ≤ (n * A + n * A) * E := mul_nonneg (add_nonneg hN hN) hE
    have bound (l : ℕ) : ‖y l i‖ ≤ (n * A + n * A) * E * B^r.card :=
      ih (x := y) (e := f)
        (fun a ha => gap a (Multiset.mem_cons_of_mem ha))
        (fun a ha => size a (Multiset.mem_cons_of_mem ha))
        hF (input hA hd he (size z (Multiset.mem_cons_self _ _)))
        (fun k => congrArg (remove D z) (per k)) (transformed rec z)
        (fun k => by have hk := kill k; rw [drop] at hk; exact hk) l i
    have step (l : ℕ) : x (l+1) i = z * x l i + (y l i + e l i) := by
      rw [rec, Pi.add_apply]
      simp only [y, remove, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hc (l : ℕ) : ‖y l i + e l i‖ ≤ (n * A + n * A) * E * B^r.card + E :=
      (norm_add_le _ _).trans (add_le_add (bound l) (he _ _))
    rw [Multiset.card_cons]
    calc
      _ ≤ K * ((n * A + n * A) * E * B^r.card + E) :=
        scalar (a := fun l => x l i) hs (fun l => congrFun (per l) i)
          step hc (gap z (Multiset.mem_cons_self _ _)) t
      _ ≤ K * ((n * A + n * A) * E * B^r.card + E * B^r.card) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hR) hK
      _ ≤ E * B^r.card + K * ((n * A + n * A) * E * B^r.card + E * B^r.card) :=
        le_add_of_nonneg_left (hE.trans hR)
      _ = E * B^(r.card+1) := by rw [pow_succ]; unfold B; ring

end SLC.PeriodHeight
