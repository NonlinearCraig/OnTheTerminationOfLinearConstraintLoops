import SLC.Paper.AffinePolyaAverageEndpoint

/-!
# Quantitative Bernstein averaging on a single grid

The scalar entry of each sampled vector is described by its Bernstein
coordinates. A common height, a middle margin and the two local power
expansions suffice to bound every coefficient of the degree-elevated
average. The middle coefficient is strictly positive.
-/

namespace SLC.Saturated.Averaging
open Finset Polynomial
noncomputable section

structure Grid (D : ℕ) (b : ℕ → ℝ → ℝ) (H ρ δ : ℝ) : Prop where
  control : Control D b H
  small : ρ < 1/10
  left : ∃ a c, Endpoint D a c (3*ρ) ∧ sample D b 0 = endpointPoly false D c
  right : ∃ a c, Endpoint D a c (3*ρ) ∧ sample D b 1 = endpointPoly true D c
  fixedLeft : ∀ u ∈ Set.Icc (0 : ℝ) ρ, sample D b u = sample D b 0
  fixedRight : ∀ u ∈ Set.Icc (1-ρ) 1, sample D b u = sample D b 1
  middle : ∀ u ∈ Set.Icc (ρ/2) (1-ρ/2), δ ≤ diagonal D b u

variable {D N l : ℕ} {b : ℕ → ℝ → ℝ} {H ρ δ : ℝ}

theorem local_distance (hN : 0 < N) (hl : l ≤ N+D)
    {j : ℕ} (hj : j ≤ N) (jl : j ≤ l) (lj : l ≤ j+D) :
    |node N j - atNode N D l| ≤ (D : ℝ)/N := by
  have h : urn N D l (l-j) ≠ 0 := by
    have p : 0 < N.choose j := Nat.choose_pos hj
    have q : 0 < D.choose (l-j) := Nat.choose_pos (by omega)
    have r : 0 < (N+D).choose l := Nat.choose_pos hl
    rw [urn,if_pos (Nat.sub_le _ _),Nat.sub_sub_self jl]
    positivity
  simpa only [Nat.sub_sub_self jl] using distance hN hl (by omega : l-j ≤ D) h

theorem Grid.nonnegative (g : Grid D b H ρ δ) (hN : 0 < N)
    (mesh : (D : ℝ)/N < ρ/2)
    (precision : H*D/N + H*D*(D-1)/((N+D : ℕ) : ℝ) < δ)
    (l : ℕ) : 0 ≤ (average N D b).coeff l := by
  by_cases hl : l ≤ N+D
  · have rp : 0 < ρ := by linarith [show 0 ≤ (D : ℝ)/N by positivity]
    have np : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
    by_cases left : atNode N D l < ρ/2
    · obtain ⟨a,c,endpoint,power⟩ := g.left
      refine endpoint_nonneg false hl ?_ power endpoint ?_
      · intro j hj jl lj
        apply g.fixedLeft
        have hi := (abs_le.mp (local_distance hN hl hj jl lj)).2
        exact ⟨by unfold node; positivity,by linarith⟩
      · change atNode N D l ≤ 3*ρ
        linarith
    by_cases right : 1-ρ/2 < atNode N D l
    · obtain ⟨a,c,endpoint,power⟩ := g.right
      refine endpoint_nonneg true hl ?_ power endpoint ?_
      · intro j hj jl lj
        apply g.fixedRight
        have lo := (abs_le.mp (local_distance hN hl hj jl lj)).1
        exact ⟨by linarith,(div_le_one np).mpr (Nat.cast_le.mpr hj)⟩
      · have mp : (0 : ℝ) < ((N+D : ℕ) : ℝ) := by positivity
        change ((N+D-l : ℕ) : ℝ) / ((N+D : ℕ) : ℝ) ≤ 3*ρ
        rw [Nat.cast_sub hl,sub_div,div_self mp.ne']
        unfold atNode at right
        linarith
    exact (interior_coeff hN hl g.control
      (precision.trans_le (g.middle _ ⟨le_of_not_gt left,le_of_not_gt right⟩))).le
  · rw [product,Nat.choose_eq_zero_of_lt (not_le.mp hl),Nat.cast_zero,zero_mul]

theorem midpoint (h : 2 ≤ N+D) (tiny : ρ < 1/10) :
    atNode N D ((N+D)/2) ∈ Set.Icc (ρ/2) (1-ρ/2) := by
  let M := N+D
  have low : (M : ℝ) ≤ 3*((M/2 : ℕ) : ℝ) := by exact_mod_cast (show M ≤ 3*(M/2) by omega)
  have high : 2*((M/2 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 2*(M/2) ≤ M by omega)
  have pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  change ρ/2 ≤ ((M/2 : ℕ) : ℝ)/M ∧ ((M/2 : ℕ) : ℝ)/M ≤ 1-ρ/2
  rw [le_div_iff₀ pos,div_le_iff₀ pos]
  constructor <;> linarith [mul_lt_mul_of_pos_right tiny pos]

theorem Grid.average (g : Grid D b H ρ δ) (hN : 2 ≤ N)
    (mesh : (D : ℝ)/N < ρ/2)
    (precision : H*D/N + H*D*(D-1)/((N+D : ℕ) : ℝ) < δ) :
    (∀ l, 0 ≤ (Averaging.average N D b).coeff l) ∧
    Averaging.average N D b ≠ 0 ∧
    (Averaging.average N D b).coeff 0 = b 0 0 ∧
    (Averaging.average N D b).support ⊆ range (N+D+1) := by
  have hn : 0 < N := by omega
  refine ⟨g.nonnegative hn mesh precision,?_,initial _ _ _,degree_support _ _ _⟩
  have middle := g.middle _ (midpoint (N := N) (D := D) (by omega) g.small)
  have pos := interior_coeff hn (Nat.div_le_self (N+D) 2) g.control (precision.trans_le middle)
  intro zero
  rw [zero,coeff_zero] at pos
  exact lt_irrefl _ pos

theorem explicit_precision (hN : 0 < N) (hp : 0 < H)
    (capacity : H^2*((D : ℝ) + D^2) < N) :
    H*D/N + H*D*(D-1)/((N+D : ℕ) : ℝ) < H⁻¹ := by
  have np := Nat.cast_pos (α := ℝ) |>.mpr hN
  have top : H*D*(D-1)/((N+D : ℕ) : ℝ) ≤ H*D*D/N := by
    calc
      _ ≤ H*D*D/((N+D : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith)
          (by positivity)) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) np (Nat.cast_le.mpr (Nat.le_add_right _ _))
  apply lt_of_le_of_lt (add_le_add_right top _)
  rw [← add_div,← one_div,div_lt_div_iff₀ np hp]
  linarith

end
end SLC.Saturated.Averaging
