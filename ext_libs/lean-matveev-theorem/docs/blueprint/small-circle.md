# Proving [M] Lemma 16.1 (16.3) (`lemma161_small_circle`)

Done 2026-11-28. Formerly a cited 📌 `sorry` in `Matveev/Cited/Interpolation.lean`; the statement
is unchanged. [M] states (16.3) without proof (it cites [1] Lemma 9.1). This proof was found without
access to [1]. *Added 2026-11-30:* [1] Lemma 9.1 (pp. 748–750), read since, proves it for more general
products. It has the same two cases (`r = |z − x|/2` and `r = δ/2`). In the first it bounds each ratio
`|z − y|/|ζ − y|` by 2 or 4 (for `X ≥ 3`, `4·2^{X−1} < e^X`), which is simpler than `F_le`. In the second
it moves the circle to the centre and uses double factorials and Stirling's formula, where we use
`G_le`. Pairing symmetric nodes occurs in both.

Setting (`δ`-units): nodes `c_j = (j − (X−1)/2)δ`, real `z` off the nodes, `d = min_j |z − c_j|`,
`r = ½ min(δ, d)`, `|ξ − c_k| = r`, `z₀ = max(|z|, ½δX)`. Claim:
`|P(z)| ≤ (2e z₀/(δX))^X |P(ξ)|`.

Numerically the worst ratio is ≈ 0.5, attained as `|z| → ∞` with `k` in the middle, and 0.74 for
`X = 1`, so the proof has to be sharp up to a factor of about 2.

## Ingredients (`Matveev/SmallCircle.lean`)

* **Lower bound on the small circle** (`lo_le_norm_apPc`). Let `a ≤ b` be the numbers of nodes on
  the two sides of `c_k` (`a + b = X − 1`) and `s = r/δ ≤ ½`. Then
  `|P(ξ)| ≥ r δ^{X−1} lo(a, b, s)`, `lo(a,b,s) = ∏_{m<a}((m+1)² − s²) · ∏_{a≤m<b}(m+1−s)`.
  Only `t = Re ξ − c_k` (`|t| ≤ r`) is used. The nodes at the same distance on the two sides are
  paired, `|t + m||t − m| = m² − t²`. This pairing is what makes the `|z| → ∞` case work.
* **Upper bound near a node** (`norm_apPc_le_near`): with `d = |z − c_{j₀}|`,
  `|P(z)| ≤ d δ^{X−1} ∏_{m<X−1}(m + 1 + d/δ)`.
* **Far bound** (`norm_apPc_le_pow`): `|P(z)| ≤ P(z₀) ≤ z₀^X` (first step of (16.2), and
  `P(z₀)² = ∏(z₀² − c_j²)`).

## Two product inequalities (`Matveev/SmallCircleIneq.lean`)

* `d < δ` (`r = d/2`): **`F_le`**, `2∏_{m<a+b}(m+1+2s) ≤ e^{a+b+1} lo(a,b,s)` for `0 ≤ s ≤ ½`,
  `a ≤ b`, `(a,b) ≠ (0,1)`. A step `b → b+1` (for `b ≥ 1`) and a diagonal step
  `(a,a) → (a+1,a+1)` (for `a ≥ 1`) each multiply the left side by at most the factor on the
  right. Base cases are `(0,0)`, `(1,1)` and `(0,2)`. The exception `X = 2`, `(a,b) = (0,1)`, needs
  `z₀ ≥ δ/2 + d` when `d > δ/2` (`x2_key`).
* `d ≥ δ` (`r = δ/2`): **`G_le`**, `2(X/(2e))^X ≤ lo(a,b,½)`. The step in `b` uses
  `(1+1/X)^X ≤ e`, and needs `b ≥ a+1`. The diagonal `G(a,a)·e^{1/(3(2a+1))}` is nonincreasing, by
  Robbins' bound `(x+½)log(1+1/x) ≤ 1 + 1/(12x(x+1))` at half-integers `x` (`robbins`, from
  `Real.hasSum_log_one_add_inv` as in Mathlib's Stirling file). So `G(a,a) ≤ e^{−2/3}`, and
  `(a,a) → (a,a+1)` costs at most `e^{1/(2a+1)}`.
