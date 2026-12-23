import SLC.Paper.RegularSignsInduction

/-! # Denominator-cleared change of rate in Lemma 65 -/

open Polynomial

namespace SLC.RegularSigns.Shift
open Finset
noncomputable section

def warp (η β : ℝ) (b : ℕ) (p : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ range (b+1), C (p.coeff k) * X^k * (C η + C β * X)^(b-k)

end
end SLC.RegularSigns.Shift
