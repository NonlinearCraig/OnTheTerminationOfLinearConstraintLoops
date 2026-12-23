import SLC.Paper.Iteration

/-!
# The threshold and signal of the compiled iteration

The initial vector is (0,l,r,1). The probability vector is
(1-τ,0,0,τ). The right stack's digit is read at coordinate 2.
-/

namespace SLC.Iteration
open Bellman Finset

def start (x : X) : Z := Fin.cons 0 x

def probability (τ : ℚ) : Z := fun j =>
  (1-τ)*Signal.basis 0 j + τ*Signal.basis 3 j

theorem prob {τ : ℚ} (l : 0 ≤ τ) (u : τ ≤ 1) : Prob (probability τ) := by
  have a := Signal.basis_prob (K := ℚ) (0 : Fin 4)
  have b := Signal.basis_prob (K := ℚ) (3 : Fin 4)
  refine ⟨fun j => add_nonneg (mul_nonneg (sub_nonneg.mpr u) (a.1 j))
    (mul_nonneg l (b.1 j)),?_⟩
  simp only [probability,sum_add_distrib,← mul_sum,a.2,b.2]
  ring

theorem start_cube {x : X} (h : Cube x) : Cube (start x) := by
  intro j
  cases j using Fin.cases with
  | zero => exact ⟨le_refl 0,zero_le_one⟩
  | succ i => exact h i

theorem project_start (x : X) : project (start x) = x := by
  funext i
  simp [project,start]

theorem signal_eq (y : Z) (τ : ℚ) :
    y 2 - dot (probability τ) y = project y 1 - τ*project y 2 := by
  have e : dot (probability τ) y = (1-τ)*dot (Signal.basis 0) y + τ*dot (Signal.basis 3) y := by
    simp only [dot,probability,add_mul,mul_assoc,sum_add_distrib,mul_sum]
  rw [e,Signal.dot_basis,Signal.dot_basis]
  change y 2 - ((1-τ)*y 0 + τ*y 3) = y 2-y 0-τ*(y 3-y 0)
  ring

variable {G : X → X} {M : Model ℚ 4} {C : ℕ}

/-- The exact identity holds without requiring the third component
of G to copy the scale. -/
theorem Compiled.signal (h : Compiled G M C) (hG : Represented G)
    (x : X) (τ : ℚ) (j : ℕ) :
    Signal.gap M (start x) (probability τ) 2 j =
      ((G^[j] x) 1 - τ*(G^[j] x) 2) / (C : ℚ)^j := by
  have cp := h.positive
  have e := h.iterate hG (start x) j
  rw [project_start] at e
  rw [Signal.gap,signal_eq,e]
  apply (eq_div_iff (by positivity)).mpr
  simp only [scale]
  ring

theorem Compiled.power (h : Compiled G M C) (hG : Represented G) (x : X) (τ : ℚ)
    (j : ℕ) (one : G^[j] x 2 = 1) :
    dot (probability τ) ((F M)^[j] (start x)) < (F M)^[j] (start x) 2 ↔
      τ < G^[j] x 1 := by
  have cp := h.positive
  rw [← sub_pos]
  change 0 < Signal.gap M (start x) (probability τ) 2 j ↔ _
  rw [h.signal hG,one,mul_one,lt_div_iff₀ (by positivity),zero_mul,sub_pos]

/-- A separated output predicate at the stack coordinates. -/
def Separated (G : X → X) (x : X) (τ δ : ℚ) (O : ℕ → Prop) : Prop :=
  ∀ j, G^[j] x 2 = 1 ∧ (O j → τ+δ ≤ G^[j] x 1) ∧ (¬ O j → G^[j] x 1 ≤ τ-δ)

theorem Compiled.separation (h : Compiled G M C) (hG : Represented G)
    {x : X} {τ δ : ℚ} {O : ℕ → Prop} (s : Separated G x τ δ O) (j : ℕ) :
    (O j → δ/(C : ℚ)^j ≤ Signal.gap M (start x) (probability τ) 2 j) ∧
    (¬ O j → Signal.gap M (start x) (probability τ) 2 j ≤ -δ/(C : ℚ)^j) := by
  obtain ⟨z,yes,no⟩ := s j
  rw [h.signal hG,z,mul_one]
  constructor
  · intro y
    exact div_le_div_of_nonneg_right (by linarith only [yes y]) (by positivity)
  · intro n
    exact div_le_div_of_nonneg_right (by linarith only [no n]) (by positivity)

theorem Compiled.encodes (h : Compiled G M C) (hG : Represented G)
    {x : X} {τ δ : ℚ} {O : ℕ → Prop} (s : Separated G x τ δ O) (hd : 0 < δ) :
    SignalBridge.Encodes M (start x) (probability τ) 2 O (C : ℝ) (δ : ℝ) := by
  intro j
  obtain ⟨a,b⟩ := h.separation hG s j
  unfold SignalBridge.g
  constructor
  · intro o
    exact_mod_cast a o
  · intro o
    exact Rat.cast_nonpos.mpr ((b o).trans
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (by positivity)))

/-- Choose the iteration map, the probability vector and the decay
constant once, before quantifying over input vectors and output times. -/
theorem fixed_signal (hG : Represented G) {τ : ℚ} (l : 0 ≤ τ) (u : τ ≤ 1) :
    ∃ (M : Model ℚ 4) (μ : Z) (C : ℕ), Compiled G M C ∧ Prob μ ∧
      ∀ x, Cube x → Cube (start x) ∧
      (∀ j : ℕ, G^[j] x 2 = 1 →
        (dot μ ((F M)^[j] (start x)) < (F M)^[j] (start x) 2 ↔ τ < G^[j] x 1)) ∧
      ∀ (O : ℕ → Prop) (δ : ℚ), 0 < δ → Separated G x τ δ O →
        SignalBridge.Encodes M (start x) μ 2 O (C : ℝ) (δ : ℝ) := by
  obtain ⟨M,C,h⟩ := compile G hG
  exact ⟨M,probability τ,C,h,prob l u,fun x hx =>
    ⟨start_cube hx,h.power hG x τ,fun _ _ hd s => h.encodes hG s hd⟩⟩

end SLC.Iteration
