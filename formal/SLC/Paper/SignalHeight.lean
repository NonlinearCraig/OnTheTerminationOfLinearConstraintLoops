import SLC.Paper.SingleStart
import SLC.Paper.MachineConsequences

/-!
# Coefficient constraints from individual output times

For the size argument of Corollary 60, even a single positive signal
forces a lower bound on the budget coefficient. The key comparison uses
the final exact edge and a zero-scale edge with the same reserve. It
retains the factor multiplying the clock before using its lower bound.

The projected rows are chosen once. The same reachable 14-coordinate
relation has both the finite-output ranking and the new coefficient bound.
-/

namespace SLC.FirstComponent

variable {Y : Type} {A : Data Y} {D : ℝ → Prop} {L : ℕ} {g : ℕ → ℝ}
  {f : ℝ → ℝ → Y → ℝ} {p q c : ℝ}

/-- The necessary slope inequality from the final edge of a prescribed
positive stage. A strict violation can be magnified beyond the constant
drop by choosing an arbitrarily large integral scale at this very stage. -/
theorem slope_at (dom : ∀ n : ℕ, D n) (hl : 2 ≤ L)
    (bounds : ∀ h j y, 0 ≤ h → Path A h j y → -h ≤ A.signal y ∧ A.signal y ≤ h)
    (hit : Attained A L g) (drop : Decreases A D L f p q c)
    {j : ℕ} (pos : 0 < g j) :
    1 ≤ c ∧ c * (L : ℝ)^(2*j+1) * g j ≤ q * ((L : ℝ)-1) := by
  have zero (s : ℕ) : 1 ≤ p * (s : ℝ) + c := by
    have h := drop _ _ (paired dom s 0).2
    simp only [even,odd,Nat.cast_zero,Nat.cast_add,Nat.cast_one] at h
    linarith only [h]
  have hc : 1 ≤ c := by simpa using zero 0
  refine ⟨hc,?_⟩
  by_contra! high
  let loss := c * (L : ℝ)^(2*j+1) * g j - q * ((L : ℝ)-1)
  have lp : 0 < loss := sub_pos.mpr high
  obtain ⟨k,a,y,hk,path,v,eq⟩ := hit j pos (2*c/loss)
  have kpos : (0 : ℝ) < k :=
    (div_pos (mul_pos (by norm_num) (zero_lt_one.trans_le hc)) lp).trans hk
  have kp : 0 < k := by exact_mod_cast kpos
  have ln : 0 < L := by omega
  have large : 2*c < c*a - q*((L : ℝ)*k-k) := by
    rw [eq,Nat.cast_mul,Nat.cast_pow]
    exact ((div_lt_iff₀ lp).mp hk).trans_eq (by unfold loss; ring)
  have bad := drop _ _ (last_edge dom bounds (by positivity) rfl path v)
  simp only [even,odd,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] at bad
  have cancel := zero (2*(L^(2*j+1)*k))
  simp only [Nat.cast_mul,Nat.cast_ofNat] at cancel
  linarith only [bad,cancel,large]

/-- This upper bound is valid for every stage, including stage zero. -/
theorem signal_bound (dom : ∀ n : ℕ, D n) (hl : 2 ≤ L)
    (bounds : ∀ h j y, 0 ≤ h → Path A h j y → -h ≤ A.signal y ∧ A.signal y ≤ h)
    (hit : Attained A L g) (drop : Decreases A D L f p q c) (j : ℕ) :
    (L : ℝ)^(2*j) * g j ≤ |q| := by
  rcases le_or_gt (g j) 0 with nonpos|pos
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) nonpos).trans (abs_nonneg _)
  obtain ⟨hc,slope⟩ := slope_at dom hl bounds hit drop pos
  have lp : (2 : ℝ) ≤ L := by exact_mod_cast hl
  apply le_of_mul_le_mul_right _ (by linarith : (0 : ℝ) < L)
  calc
    _ = (L : ℝ)^(2*j+1) * g j := by rw [pow_succ]; ring
    _ ≤ c * (L : ℝ)^(2*j+1) * g j :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hc) pos.le
    _ ≤ q * ((L : ℝ)-1) := slope
    _ ≤ |q| * ((L : ℝ)-1) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    _ ≤ |q| * (L : ℝ) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

/-- One sufficiently large signal already contradicts unit decrease. -/
theorem no_first_at (dom : ∀ n : ℕ, D n) (hl : 2 ≤ L)
    (bounds : ∀ h j y, 0 ≤ h → Path A h j y → -h ≤ A.signal y ∧ A.signal y ≤ h)
    (hit : Attained A L g) (j : ℕ) (high : |q|+1 < (L : ℝ)^(2*j)*g j) :
    ¬ Decreases A D L f p q c := by
  intro drop
  exact high.not_ge ((signal_bound dom hl bounds hit drop j).trans
    (le_add_of_nonneg_right zero_le_one))

end SLC.FirstComponent

namespace SLC.SignalHeight

open Bellman FirstComponent FlowRows GatedRows SignalBridge SingleStart

/-- Expose the q coefficient of the same expression as in
StackConsequences.First. The stationary part may even be nonlinear. -/
def FirstWithQ (E : Point 4 → Point 4 → Prop) (q : ℝ) : Prop :=
  ∃ (f : ℝ → ℝ → Pair 4 → ℝ) (p c β : ℝ),
    let F := fun x : X 4 => f x.h x.s x.y + p*x.p + q*x.q + c*x.c
    ∀ x z, E x z → 1 ≤ F x.1 + β*x.2 - (F z.1 + β*z.2)

theorem first_iff (E : Point 4 → Point 4 → Prop) :
    StackConsequences.First E ↔ ∃ q, FirstWithQ E q := by
  constructor
  · rintro ⟨f,p,q,c,β,h⟩
    exact ⟨q,f,p,c,β,h⟩
  · rintro ⟨q,f,p,c,β,h⟩
    exact ⟨f,p,q,c,β,h⟩

def Estimate (E : Point 4 → Point 4 → Prop) (L : ℕ) (C δ : ℝ) (O : ℕ → Prop) : Prop :=
  ∀ q : ℝ, FirstWithQ E q → ∀ j, O j → ((L : ℝ)^2/C)^j * δ ≤ |q|+1

variable {M : Model ℚ 4} {U : Finset (Row M → ℚ)} {v μ : V ℚ 4}
    {D : ℝ → Prop} {L : ℕ} {C δ : ℝ} {O : ℕ → Prop}

/-- Projection to the gated rows removes the auxiliary coefficient.
The remaining variables satisfy the exact stage-wise bound. -/
theorem live_bound (dom : ∀ n : ℕ, D n) (hl : 2 ≤ L) (hv : Cube v) (hp : Prob μ)
    (s : Signal.Shared M U v μ 2) {q : ℝ}
    (dec : FirstWithQ (Live M U v μ 2 D L) q) (j : ℕ) :
    (L : ℝ)^(2*j) * g M v μ 2 j ≤ |q| := by
  obtain ⟨f,p,c,β,drop⟩ := dec
  let F := fun x : X 4 => f x.h x.s x.y + p*x.p + q*x.q + c*x.c
  have onRows := ((SingleStart.first_iff M U v μ 2 D dom L hv F β).mp drop).2
  refine signal_bound (A := system M U v μ 2 D dom) (f := f) (p := p) (c := c) dom hl
    (fun _ _ _ => SignalBridge.bounds M U v μ 2 D dom hv hp)
    (SignalBridge.hit M U v μ 2 D dom L hv hp s) ?_ j
  intro x z e
  rw [← all_eq M U v μ 2 D dom L hv] at e
  exact onRows x z e

theorem estimate (dom : ∀ n : ℕ, D n) (hl : 2 ≤ L) (hv : Cube v) (hp : Prob μ)
    (s : Signal.Shared M U v μ 2) (enc : Encodes M v μ 2 O C δ) :
    Estimate (Live M U v μ 2 D L) L C δ O := by
  intro q dec j out
  calc
    ((L : ℝ)^2/C)^j * δ = (L : ℝ)^(2*j) * (δ/C^j) := by rw [div_pow,← pow_mul]; ring
    _ ≤ (L : ℝ)^(2*j) * g M v μ 2 j := mul_le_mul_of_nonneg_left ((enc j).1 out) (by positivity)
    _ ≤ |q| := live_bound dom hl hv hp s dec j
    _ ≤ |q|+1 := le_add_of_nonneg_right zero_le_one

/-- A version of the original signal conclusion using a supplied set of
projected rows. This keeps the row choice common to the two conclusions. -/
theorem outcome (dom : ∀ n : ℕ, D n) (hl : 2 ≤ L)
    (hv : Cube v) (hp : Prob μ) (opt : Signal.Maximum M U v μ 2 ℝ)
    (s : Signal.Shared M U v μ 2) (cp : 0 < C) (dp : 0 < δ) (gap : C < (L : ℝ)^2)
    (enc : Encodes M v μ 2 O C δ) : Outcome (Live M U v μ 2 D L) O := by
  apply SingleStart.transfer M U v μ 2 D dom L hv
  rw [all_eq M U v μ 2 D dom L hv]
  obtain ⟨finite,infinite⟩ := SignalBridge.first M U v μ 2 D dom hv hp opt s hl cp dp gap
  refine ⟨?_,?_,?_,?_⟩
  · rw [ReachableSignal.clock_iff dom hl (fun _ _ _ => SignalBridge.bounds M U v μ 2 D dom hv hp)
      (fun _ _ _ => path_upper M U v μ 2 D dom opt) (SignalBridge.hit M U v μ 2 D dom L hv hp s)]
    exact ⟨fun h j out => (show 0 < δ/C^j by positivity).not_ge
      (((enc j).1 out).trans (h j)),fun h j => (enc j).2 (h j)⟩
  · rintro ⟨N,hN⟩
    exact finite ⟨N,fun j hj => (enc j).2 (hN j hj)⟩
  · intro many
    apply infinite
    intro N
    obtain ⟨j,hj,out⟩ := many N
    exact ⟨j,hj,(enc j).1 out⟩
  · intro w n p edges
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      exact prefix_bound (fun _ _ _ hh path =>
        (SignalBridge.bounds M U v μ 2 D dom hv hp hh path).2)
        w (edges 0 (Nat.succ_pos _)).1 p (fun j hj => (edges j hj).2)

/-- The same U works for every initial vector, budget base, signal,
and state subdomain containing the natural numbers. -/
theorem uniform (M : Model ℚ 4) :
    ∃ U : Finset (Row M → ℚ), ∀ (v μ : V ℚ 4), Cube v → Prob μ →
    ∀ (L : ℕ) (C δ : ℝ), 2 ≤ L → 0 < C → 0 < δ → C < (L : ℝ)^2 →
    ∀ O, Encodes M v μ 2 O C δ → ∀ D : ℝ → Prop, (∀ n : ℕ, D n) →
      Outcome (Live M U v μ 2 D L) O ∧ Estimate (Live M U v μ 2 D L) L C δ O := by
  obtain ⟨U,hu⟩ := Signal.lemma58 M
  refine ⟨U,fun v μ hv hp L C δ hl cp dp gap O enc D dom => ?_⟩
  obtain ⟨_,opt,s⟩ := hu v μ hv hp
  exact ⟨outcome dom hl hv hp opt s cp dp gap enc,estimate dom hl hv hp s enc⟩

theorem fourteen (M : Model ℚ 4) :
    ∃ U : Finset (Row M → ℚ), ∀ (v μ : V ℚ 4), Cube v → Prob μ →
    ∀ (L : ℕ) (C δ : ℝ), 2 ≤ L → 0 < C → 0 < δ → C < (L : ℝ)^2 →
    ∀ O, Encodes M v μ 2 O C δ →
      Outcome (Live M U v μ 2 onZ L) O ∧
      Outcome (Live M U v μ 2 onQ L) O ∧
      Outcome (Live M U v μ 2 onR L) O ∧
      Estimate (Live M U v μ 2 onZ L) L C δ O ∧
      Estimate (Live M U v μ 2 onQ L) L C δ O ∧
      Estimate (Live M U v μ 2 onR L) L C δ O := by
  obtain ⟨U,hu⟩ := uniform M
  refine ⟨U,fun v μ hv hp L C δ hl cp dp gap O enc => ?_⟩
  have all := hu v μ hv hp L C δ hl cp dp gap O enc
  obtain ⟨z,ez⟩ := all onZ naturalsZ
  obtain ⟨q,eq⟩ := all onQ naturalsQ
  obtain ⟨r,er⟩ := all onR naturalsR
  exact ⟨z,q,r,ez,eq,er⟩

end SLC.SignalHeight
