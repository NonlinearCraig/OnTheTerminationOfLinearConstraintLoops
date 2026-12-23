import SLC.Paper.IntegerLiftSupport

/-!
# From the local criterion to a quantitative supported-row bound

At the midpoint use the integer normalization of eᵢ − ε 1 with
ε = 1 / 2^(H+1). The two quantitative inputs are isolated below.
Both concern only the support J, after deletion of zero components.
-/

namespace SLC.IntegerLift
open Dual Slacks Chain Finset Polynomial Saturated

variable {n r s : ℕ} (A B : Fin r → Fin n → ℚ) (p : Fin s → Fin r)

/-- The midpoint consequence needed from Lemma 25. The positive lower
bound may be the attained optimum η(1/2), and only its denominator matters. -/
def MidpointHeight (H : ℕ) : Prop :=
  ∀ {s : ℕ} (p : Fin s → Fin r), Support A B p →
    ∀ R, Projected A B p R → Interior R →
    ∃ (a b : ℕ), 0 < a ∧ 0 < b ∧ b ≤ 2^H ∧
      ∃ v ∈ feasibleSet R (1/2), ∀ j, (a : ℝ) / b ≤ v j

/-- Only the runtime sufficiency direction of Theorem 24 is needed,
with the supplied degree bound for objectives of bounded bit length. -/
def Degree24 (bits degree : ℕ) : Prop :=
  ∀ {s : ℕ} (p : Fin s → Fin r), Support A B p →
    ∀ R, Projected A B p R → Interior R →
    ∀ c : Fin s → ℤ, (∀ j, (c j).natAbs ≤ 2^bits) →
    0 < phi R (fun j => (c j : ℝ)) (1/2) →
    ∃ d ≤ 2^degree, ∃ Y, PolyKernel (A ∘ p) (B ∘ p) d Y ∧
      0 < ∑ j, atOne (Y j) * (c j : ℚ)

def incentive (H : ℕ) (i j : Fin s) : ℤ :=
  (if j = i then 2^(H+1) else 0) - 1

theorem incentive_height (H : ℕ) (i j : Fin s) :
    (incentive H i j).natAbs ≤ 2^(H+1) := by
  have h : 0 < (2 : ℕ)^(H+1) := Nat.pow_pos (by decide)
  have e : (2 : ℤ)^(H+1) = ((2^(H+1) : ℕ) : ℤ) := by norm_cast
  unfold incentive
  rw [e]
  split <;> omega

theorem incentive_sum {K : Type} [Field K] (H : ℕ) (i : Fin s) (v : Fin s → K) :
    (∑ j, (incentive H i j : K) * v j) = 2^(H+1) * v i - ∑ j, v j := by
  simp [incentive,sub_mul,ite_mul,sum_sub_distrib]

theorem incentive_positive {H : ℕ} (bound : MidpointHeight A B H)
    (hs : Support A B p) {R} (proj : Projected A B p R) (h : Interior R) (i : Fin s) :
    0 < phi R (fun j => (incentive H i j : ℝ)) (1/2) := by
  obtain ⟨a,b,ha,hb,le,v,hv,minv⟩ := bound p hs R proj h
  have bp : 0 < (b : ℝ) := by exact_mod_cast hb
  have lo : (1 : ℝ) ≤ 2^H * v i := by
    calc
      (1 : ℝ) ≤ a := by exact_mod_cast ha
      _ ≤ v i * b := (div_le_iff₀ bp).mp (minv i)
      _ = b * v i := mul_comm _ _
      _ ≤ 2^H * v i := mul_le_mul_of_nonneg_right (by exact_mod_cast le) (hv.1 _)
  apply lt_of_lt_of_le _ (le_phi R _ hv)
  rw [dotProduct,incentive_sum,hv.2.2,pow_succ',mul_assoc]
  linarith only [lo]

def spread (u : Fin s → ℚ) (i : Fin r) : ℚ :=
  ∑ j, if p j = i then u j else 0

theorem spread_at (hp : Function.Injective p) (u : Fin s → ℚ) (j : Fin s) :
    spread p u (p j) = u j := by simp [spread,hp.eq_iff]

theorem spread_sum (u : Fin s → ℚ) (g : Fin r → ℚ) :
    (∑ i, spread p u i * g i) = ∑ j, u j * g (p j) := by
  simp only [spread,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem spread_kernel {d : ℕ} {u : ℕ → Fin s → ℚ}
    (h : Kernel (forms (A ∘ p)) (forms (B ∘ p)) d u) :
    Kernel (forms A) (forms B) d (fun t => spread p (u t)) := by
  refine ⟨?_,fun x => ?_,fun t ht x => ?_,fun x => ?_⟩
  · intro t ht i
    exact sum_nonneg fun j _ => by split; exact h.1 t ht j; exact le_rfl
  · rw [spread_sum]; exact h.2.1 x
  · rw [spread_sum,spread_sum]; exact h.2.2.1 t ht x
  · rw [spread_sum]; exact h.2.2.2 x

theorem incentive_mass {d H : ℕ} {u : ℕ → Fin s → ℚ} (i : Fin s)
    (h : TimeCert (forms (A ∘ p)) (forms (B ∘ p))
      (fun j => (incentive H i j : ℚ)) d u) :
    let m := ∑ t ∈ range (d+1), ∑ j, u t j
    0 < m ∧ m < 2^(H+1) * ∑ t ∈ range (d+1), u t i := by
  have eq (t : ℕ) :
      (∑ j, u t j * (incentive H i j : ℚ)) = 2^(H+1) * u t i - ∑ j, u t j := by
    rw [← incentive_sum]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have pos := h.2
  simp only [eq,sum_sub_distrib,← mul_sum,sub_pos] at pos
  have le : ∑ t ∈ range (d+1), u t i ≤ ∑ t ∈ range (d+1), ∑ j, u t j := by
    apply sum_le_sum
    intro t ht
    exact single_le_sum (fun j _ => h.1.1 t (Nat.le_of_lt_succ (mem_range.mp ht)) j) (mem_univ _)
  have nn : 0 ≤ ∑ t ∈ range (d+1), u t i :=
    sum_nonneg fun t ht => h.1.1 t (Nat.le_of_lt_succ (mem_range.mp ht)) i
  refine ⟨lt_of_lt_of_le ?_ le,pos⟩
  by_contra! nonpos
  rw [le_antisymm nonpos nn,mul_zero] at pos
  exact not_lt_of_ge (nn.trans le) pos

theorem kernel_bound_of_local {H D : ℕ}
    (height : MidpointHeight A B H) (deg : Degree24 A B (H+1) D) :
    KernelBounds (forms A) (forms B) (2^D) (2^(H+1)) := by
  obtain ⟨s,p,hs⟩ := support_exists A B
  intro k hk
  obtain ⟨i,rfl⟩ := hs.all k hk
  obtain ⟨R,proj,h⟩ := interior_of_support A B p hs (by have := i.isLt; omega)
  have pos := incentive_positive A B p height hs proj h i
  obtain ⟨d,hd,Y,hy,obj⟩ :=
    deg p hs R proj h (incentive H i) (incentive_height H i) pos
  obtain ⟨u,hu,good⟩ := (poly_kernel_iff (A ∘ p) (B ∘ p) d
    (fun y => 0 < ∑ j, atOne (y j) * (incentive H i j : ℚ))).mpr ⟨Y,hy,obj⟩
  have ker := (matrix_kernel_iff _ _ _ _).mpr hu
  rw [objective_one (fun j => (incentive H i j : ℚ)) d u] at good
  obtain ⟨positive,le⟩ := incentive_mass A B p (u := u) (d := d) (H := H) i ⟨ker,good⟩
  refine ⟨d,fun t => spread p (u t),hd,spread_kernel A B p ker,?_⟩
  have mass (t : ℕ) : ∑ j, spread p (u t) j = ∑ j, u t j := by
    simpa using spread_sum p (u t) (fun _ => 1)
  simp only [mass,spread_at p hs.inj,Nat.cast_pow,Nat.cast_ofNat]
  exact ⟨positive,le.le⟩

theorem KernelBounds.weaken {F G : Fin r → (Fin n → ℚ) →ₗ[ℚ] ℚ} {D K D' K' : ℕ}
    (h : KernelBounds F G D K) (dd : D ≤ D') (kk : K ≤ K') : KernelBounds F G D' K' := by
  intro i hi
  obtain ⟨d,u,hd,ker,pos,le⟩ := h i hi
  refine ⟨d,u,hd.trans dd,ker,pos,le.trans (mul_le_mul_of_nonneg_right ?_ ?_)⟩
  · exact_mod_cast kk
  · exact sum_nonneg fun j hj => ker.1 j (Nat.le_of_lt_succ (mem_range.mp hj)) i

def qrows (A : Fin r → Vec n) : Fin r → Fin n → ℚ := fun i j => A i j

/-- The degree exponent and the midpoint height exponent contribute
through their maximum to the final time bound. -/
theorem time_of_local (P : Rows n r) {L H D : ℕ}
    (bits : InputBits P L) (hc : ∀ i, -((2 : ℤ)^L) ≤ P.rhs i)
    (height : MidpointHeight (qrows P.A) (qrows P.B) H)
    (degree : Degree24 (qrows P.A) (qrows P.B) (H+1) D) :
    (scaleCheck P L (max D (H+1)) = true ↔ FiniteRuntime P) ∧
    (FiniteRuntime P → ∀ k, Length P k →
      k < 2^(runtimeExponent n L (max D (H+1)))) := by
  apply quantitative_time P bits hc
  exact (kernel_bound_of_local _ _ height degree).weaken
    (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

end SLC.IntegerLift
