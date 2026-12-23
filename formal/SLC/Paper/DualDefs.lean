import SLC.Paper.ChainDefs

/-! Coefficients of the two vector polynomial certificates in Proposition 18.
The vector polynomial is stored as the list of coefficients u 0, ..., u d.
Only these coefficients are constrained. -/

namespace SLC.Dual

variable {K X I : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup X] [Module K X] [Fintype I]

/-- All coefficients are nonnegative and every coefficient of
`(Cᵀ + z Bᵀ)Y(z)` vanishes, including degrees zero and d + 1. -/
def Kernel (C B : I → X →ₗ[K] K) (d : ℕ) (u : ℕ → I → K) : Prop :=
  (∀ t ≤ d, ∀ i, 0 ≤ u t i) ∧
  (∀ x, (∑ i, u 0 i * C i x) = 0) ∧
  (∀ t < d, ∀ x, (∑ i, u t i * B i x) + (∑ i, u (t+1) i * C i x) = 0) ∧
  (∀ x, (∑ i, u d i * B i x) = 0)

/-- Equation (14), with objective at zero. -/
def RankCert (A B : I → X →ₗ[K] K) (c : I → K) (d : ℕ) (u : ℕ → I → K) : Prop :=
  Kernel (fun i => A i + B i) B d u ∧ 0 < ∑ i, u 0 i * c i

/-- Equation (15), with objective at one. -/
def TimeCert (A B : I → X →ₗ[K] K) (c : I → K) (d : ℕ) (u : ℕ → I → K) : Prop :=
  Kernel A B d u ∧ 0 < ∑ t ∈ Finset.range (d+1), ∑ i, u t i * c i

end SLC.Dual

