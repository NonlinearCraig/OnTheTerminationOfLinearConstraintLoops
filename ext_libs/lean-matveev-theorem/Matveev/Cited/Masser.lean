module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Matveev.DiscHeight

/-!
# The discriminant of `ℚ(α₁, …, αₙ)` ([M] Lemma 14.1)

✅ **Formerly cited, now proved** (`Matveev/DiscHeight.lean`, 2026-11-30). E. M. Matveev, Izv.
Math. 64:6 (2000) ([M]), §14, Lemma 14.1
(p. 1246). [M] quotes it from [1] (Matveev, Izv. Math. 62 (1998), part I), Lemma 6.2.
[M] says that Yu states it with reference to a letter of Masser to Wüstholz (1990). If `K = ℚ(α₁, …, αₙ)` has degree `D`, then

`ln |Δ(K)| ≤ D ln D + 2D(D − 1) max_j h(α_j)`.

Transcription notes.
* `h` is the absolute logarithmic Weil height, so `D h(α) = logHeight₁ α` (Mathlib). The bound
  reads `ln|Δ(K)| ≤ D ln D + 2(D − 1) a` for any `a ≥ logHeight₁ α_j` (all `j`).
* `K = ℚ(α₁, …, αₙ)` is `IntermediateField.adjoin ℚ (Set.range α) = ⊤`.
* For a single generator this is the classical `|disc| ≤ D^D M(α)^{2D−2}` (Mahler measure).
* ✅ Statement as transcribed from the page image, p. 1246 (2026-11-26), and checked against [1] (6.6),
  p. 741 (2026-11-30).
-/

@[expose] public section

open NumberField Real Height

namespace Matveev

/-- ✅ **[M] Lemma 14.1** (see the module docstring). -/
theorem masser_discr {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] (α : ι → K)
    (hK : IntermediateField.adjoin ℚ (Set.range α) = ⊤) {a : ℝ}
    (ha : ∀ j, logHeight₁ (α j) ≤ a) :
    log |(discr K : ℝ)| ≤
      Module.finrank ℚ K * log (Module.finrank ℚ K) + 2 * ((Module.finrank ℚ K : ℝ) - 1) * a :=
  DiscHeight.log_discr_le α hK ha

end Matveev
