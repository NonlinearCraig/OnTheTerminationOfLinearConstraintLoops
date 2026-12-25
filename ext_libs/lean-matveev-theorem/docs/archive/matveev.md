# Blueprint M6: Matveev's theorem

> **Archived (2026-11-28).** A historical planning note, kept for the record. It is superseded by `docs/blueprint/m6c.md` and `docs/blueprint/pdf-transcriptions.md`; see `docs/README.md`.

Goal: close `matveev` and `matveev_real` in `Matveev/Statement.lean` (the contract), following
E. M. Matveev, *An explicit lower bound for a homogeneous rational linear form in the
logarithms of algebraic numbers. II*, Izv. Math. 64:6 (2000) 1217–1269 (below: [M]), and the
reduction of Bugeaud–Mignotte–Siksek, Ann. of Math. 163 (2006), proof of Theorem 9.4 ([BMS]).

Status legend: ✅ done, 🔶 in progress, ⬜ not started, 📌 cited (a labelled `sorry`-ed theorem,
transcribed from the source; Lean tracks everything that depends on it).

## 0. What changes compared with M5

* **Explicit constants everywhere.** The contract fixes `C(n) = 3·30^{n+4}(n+1)^{5.5}` and
  `CReal(n) = 1.4·30^{n+3} n^{4.5}`. Baker's Theorem 3.1 (M5b) cannot give these: its constant is
  ineffective in our formalization (`siegelConst K` is a `Classical.choose`) and in any case has
  the wrong shape. So M6 is a formalization of [M] itself, with its numerics.
* **Little slack.** [M] §21 derives Corollary 2.3 from Theorem 2.1 with "direct calculation for
  small `n`", and [BMS] then loses another factor. Any lemma we replace by a weaker one forces a
  re-check of the final constant. Rule for M6: every substitute lemma must be *at least as
  strong* as [M]'s statement, or its loss must be recomputed against the contract before it is
  adopted.
* **Size.** [M] is 53 pages against about 12 for Baker Ch. 3, and it cites several results
  from other papers. M6 is therefore split so that each phase ends in a checked statement, and
  the cited inputs are isolated (section 2).

What carries over from M5 (with explicit constants to be added where needed): heights and
Liouville (`Liouville.lean`, `HeightArith.lean`, `Size.lean`), sized numbers (`Sized.lean`),
binomial polynomials and their denominators (`BinomialPoly`, `BinomialLcm`, `BinomialDenom`),
the Hermite/Schwarz interpolation with error terms (`ApproxSchwarz*`), the field of roots and
the house-Liouville inequality (`KummerField.lean`), the extrapolation pattern
(`Baker/ExtrapCh3`, `Lemma6*`, `Lemma7*`), Euler-operator uniqueness (`ShiftVandermonde`), and
the induction/elimination pattern (`Baker/Elimination`, `Baker/Theorem31`).

## 1. Proof map of [M] and the Lean phases

[M] proves Theorem 2.1 (independent logarithms, weighted `B` of (1.3)), then Theorem 2.2
(dependent logarithms) and Corollary 2.3 in §21. [BMS] get the contract from Corollary 2.3.

### Phase M6a — the contract from Corollary 2.3 ✅ (2026-11-26)

Done: `matveev` and `matveev_real` are proved from the cited `matveev_cor23`
(first cited in `Matveev/Cited/MatveevCor23.lean`; since M6b1 proved in `Matveev/Cor23.lean`) by
`matveev_of_cor23` / `matveev_real_of_cor23` (`Matveev/ContractReduction.lean`) and the numerics
`num_complex`, `num_real` (`Matveev/ContractNumerics.lean`). Deviations from the plan below:
`|Λ'| ≤ (3/2)|Λ|` (Mathlib's `norm_log_one_add_half_le_self`), and `|b₀| ≤ Σ|b_j| ≤ nB`
(no integer `B'` needed). The numerics leave margin: complex `π e²/8 ≈ 2.90 ≤ 3`
(`χ = 2`), real `e/2 ≈ 1.36 ≤ 1.4`.

✅ **Pin resolved (2026-11-26):** `C₁(n, χ)` checked against the PDF, p. 1219 (see
`pdf-transcriptions.md`).

The original plan:

State [M] Corollary 2.3 in Lean (additive form `Λ' = b₁ ln α₁ + ⋯ + bₙ ln αₙ ≠ 0`, logarithms
possibly dependent, `A_j ≥ max{D h(α_j), |ln α_j|, 0.16}`, `B = max |b_j|`,
`ln |Λ'| > −C₁(n, χ) D² ln(eD) ln(eB)`, `χ = 1` if `K ⊂ ℝ`, else `2`) as a `sorry`-ed theorem
`matveev_cor23`, and prove `matveev` and `matveev_real` from it ([BMS] Theorem 9.4):

1. **Transcribe `C₁(n, χ)` exactly** from [M] (2.6), p. 1219. The extracted text mangles this
   formula; it must be read off the PDF page. *This is the first task.*
2. **Small `|Λ|`.** If `|Λ| ≥ 1/3` the contract holds trivially (`log |Λ| ≥ −log 3`).
3. **Lifting to logarithms.** With `z = Σ b_j Log α_j` (principal branch), `e^z = ∏ α_j^{b_j}`.
   If `|e^z − 1| < 1/3` there is `k ∈ ℤ` with `|z − 2πik| ≤ 2|e^z − 1|` (since
   `|Log(1 + w)| ≤ |w|/(1 − |w|)`) and `|2k| ≤ nB'` with the integer `B' = max |b_j| ≤ B`
   (`|Im z| ≤ π n B'`, and `|2k| ≤ nB' + 0.22` forces `|2k| ≤ nB'`). Put `b₀ = −2k`, `α₀ = −1`, `ln α₀ = πi`, `A₀ = π`
   (`h(−1) = 0`). Then `Λ' = b₀ πi + z` satisfies `|Λ'| ≤ 2|Λ|` and `Λ' ≠ 0` (else
   `∏ α_j^{b_j} = 1`).
4. **Terms with `Log α_j = 0`** (`α_j = 1`, or real case `α_j = 1`) are dropped; the lost
   factor `A_j ≥ 0.16` is paid by `0.16 · C₁(n+1) ≥ C₁(n)` (check numerically).
5. **Real case:** `σ α_j > 0`, so `z` is real and `b₀ = 0`; Corollary 2.3 with `χ = 1` and `n`
   terms.
6. **Numerics:** `π · C₁(n+1, 2) · D² ln(eD) ln(e n B) + log 2 ≤ C(n) D² (1 + log D)(1 + log nB) ∏ A_j`
   and the real analogue, using `ln(eD) = 1 + log D`, `ln(eB) = 1 + log B`. Small `n` by
   `norm_num`, large `n` by a ratio argument.

Outcome: the two contract `sorry`s are replaced by one `sorry` (`matveev_cor23`) whose
statement is a faithful transcription of [M]. This also tests the contract early: if the
numerics in step 6 failed, the contract would need discussion before any further work.

### Phase M6b — Corollary 2.3 from Theorem 2.1 ([M] §21, §4) 🔶

Sub-steps:

* ✅ **M6b1 — Corollary 2.3 from Theorem 2.2** (2026-11-26). `matveev_cor23`
  (`Matveev/Cor23.lean`) is proved from the cited `matveev_thm22`
  (`Matveev/Cited/MatveevThm22.lean`, now the only `sorry`), stated in the case
  `A_j ≥ max{D h(α_j), |ln α_j|, 0.16}` for all `j` (then [M]'s independence hypothesis holds
  with `r = 1`). Cases: `n = 1` and `B < 1.5 D ln(eD)` by Liouville (`liouville_form`);
  otherwise Theorem 2.2 with `j₀ = argmax A_j`, `W₀ ≤ 2 ln(eB)`, `C₀(n, D) ≤ C₀(n, 1) ln(eD)`
  and **(21.7) proved for all `n ≥ 2`** (`two_Cn_le_C1`, `Matveev/Cor23Numerics.lean`): Stirling,
  `(1 + 1/n)^n ≤ e` and Bernoulli for `(30/(4e²))^n` reduce it to one polynomial inequality, so
  no case-by-case computation for small `n` is needed. (21.7) fails at `n = 1` (about
  `1.29·10⁶` against `1.10·10⁶`), which is why `n = 1` goes through Liouville.
  ✅ The constants (2.2) are verified against the PDF.
* ✅ **M6b2 — Theorem 2.2 from Theorem 2.1** ([M] §21), by the number `r` of independent
  logarithms (all `A_j ≥ 0.16`, which simplifies [M]'s uses of (5.3)):
  * ✅ **M6b2a — state Theorem 2.1** (`matveev_thm21`; first cited, since M6c1 proved in
    `Matveev/Thm21.lean` from the planned irreducible case;
    until M6c; constants (2.2) verified).
  * ✅ **M6b2b — `r = n`** (`matveev_thm22_of_indep`, `Matveev/Thm22Indep.lean`). If `b_{j₀} ≠ 0`, Theorem 2.1 directly. If `b_{j₀} = 0`, Theorem 2.1 for
    the other `n − 1` terms with `B' = max{1, B A_{j₀}/A_{j₁}} ≤ 6.25 B A_{j₀}`; then
    `W₀(B') ≤ W₀(B) + ln(6.25 A_{j₀}) ≤ 6.25 A_{j₀} W₀(B)` and `6.25 C(n−1) ≤ C(n)`
    (in fact `4e C(n−1) ≤ C(n)`).
  * ✅ **M6b2c — `r = 1`** (`matveev_thm22_of_rank_one`, `Matveev/Thm22.lean`; standard axioms
    only: it needs neither Theorem 2.1 nor any citation). The `ℤ`-span of the `ln α_j` is cyclic, generated by `ln α*` with
    `α* = ∏ α_j^{c_j} ∈ K`; then `α_j = α*^{m_j}`, `Λ = (Σ b_j m_j) ln α*`, and Liouville with
    `max{D h(α*), |ln α*|} ≤ min A_j`.
  * ✅ **M6b2d — `1 < r < n`** (`matveev_thm22_mid`, `Matveev/Thm22Mid.lean`, 2026-11-26),
    with `b_{j₀} ≠ 0`. It differs from [M] in four places.
    1. *Liouville reduction* instead of (21.2)/(6.1). If `(D+1) ln 2 + Σ|b_j| A_j` is below the
       target `T`, Liouville suffices. Otherwise `T ≤ 2n B A_{j₀}` (`T_ge`), which makes `B` large.
    2. *Basis.* `S₀` is a maximal independent set among the indices `≠ j₀`, with two cases.
       Case A, `ln α_{j₀} ∈ span S₀`: `S = S₀`, and the relations are taken for all `n` logarithms.
       Case B, `ln α_{j₀}` essential: `S = S₀ ∪ {j₀}`, and the relations are taken for the other
       `n − 1` logarithms. They do not involve `j₀`, so `A_{j₀}` cancels from `B'`.
    3. *Small relations* (21.5), 📌 cited as one statement (`matveev_small_relations`,
       `Matveev/Cited/MatveevRelations.lean`). Its weighted sizes have product at most
       `4 √n (nR)^{r/2} Ω`. This bundles Lemma 4.3, (5.7) and Prop. 5.2.
    4. *Cramer* (`cramer_reduction`, `Matveev/Cramer.lean`, proved): `Δ Λ = Σ_{j∈S} b'_j ln α_j`.
       It uses the Leibniz bound `k!` instead of Hadamard: `|Δ| Ω_c ≤ k! ∏X`,
       `|b'_j| A_j Ω_c ≤ (k+1)! X_b ∏X`. This replaces Lemma 4.4.

    Then Theorem 2.1 is applied to `Λ'`, using `ln|Δ| ≤ W₀(B')` (`mid_finish`). The constant
    inequality `mid_numeric` (`Matveev/Thm22MidNumerics.lean`) replaces Lemma 21.1 and uses three
    ingredients:
    * the sharper ratio `C(m+1) ≥ 4e² C(m)`, from `(1 + 1/x)^{x+1} ≥ e`;
    * the factor `max{1, n/6}`;
    * the Liouville bound on `B`.

    A float check put the worst-case margin at a factor of about 2: `n = 22`, `r = 21`, large `D`.
  * ✅ **`b_{j₀} = 0`** (`matveev_thm22_aux`, `Matveev/Thm22.lean`): drop `j₀` and induct on `n`
    (`drop_bound`).
  * ✅ **Assembly** (`matveev_thm22`, `Matveev/Thm22.lean`): `r = dim_ℚ span(ln α_j)`, split into
    `r = n`, `r = 1` and `1 < r < n`. **Theorem 2.2 is proved from the two citations**
    `matveev_thm21` and `matveev_small_relations`.

Original plan:

* Theorem 2.1 stated in Lean (`sorry`-ed): independent logarithms, `b_n ≠ 0`, weighted
  `B = max{1, max |b_j| A_j / A_n}` (1.3), `ln |Λ| > −C(n) C₀ W₀ D² Ω`, with `C(n, χ)`, `C₀`,
  `W₀` of (2.2) (**transcribe from the PDF**).
* Theorem 2.2 from Theorem 2.1: `r = 1` by Liouville; `r = n`, `b_n = 0` by induction with the
  `f(x) = a x ln(b/x)` monotonicity argument; `1 < r < n` by eliminating the dependent
  logarithms with small integer relations (Lemma 4.3), Cramer's rule, Lemma 4.4 and Lemma 21.1.
* Corollary 2.3 from Theorem 2.2: inequality (21.7), "large `n` by growth, small `n` by direct
  calculation" — in Lean, an explicit threshold plus `norm_num` for each small `n`.
* Inputs: Lemma 4.3 ([M]'s ref. [8], Theorem 2: small independent integer relations),
  Lemma 4.4, Lemma 5.3 (lattice volumes in the logarithmic space), Proposition 5.2 (Voutier),
  Proposition 5.1 (lower bound for products of heights) — see section 2.

### Phase M6c — Theorem 2.1 ([M] §6–§20) 🔶 (M6c0, M6c1, M6c2 ✅)

**Detailed plan: `docs/blueprint/m6c.md` (2026-11-26).** It has the sub-steps M6c0–M6c7, the
citations, the risks and the order: skeleton first, then the transcription and numeric audit,
then §§8–20. The table below is the earlier overview.

| Step | [M] | Content | Reuse from M5 | New |
|---|---|---|---|---|
| T1 | §6 | Liouville: Lemma 6.1 (`|e^Λ − 1| ≥ 2^{1−D} e^{−nBA_n}`), Lemma 6.2 (`|Λ| ≥ 0.001`), Lemma 6.3 (`n = 1`), consequences (6.1)–(6.4) | `Liouville.lean` | explicit numerics |
| T2 | §7 | Inductive assumption: Lemma 7.1 (reduction to `r < n` logarithms when vectors `Z_i` with (7.3) exist) | `Baker/Elimination`, `Theorem31` pattern | weighted sum-norms |
| T3 | §8 | Generalized binomial polynomials `Δ(z, l, H)`: Lemma 8.1 (denominators, ref. [13]), 8.2, 8.3 (bounds for derivatives) | `BinomialPoly`, `BinomialLcm`, `BinomialDenom` | the `(z, l, H)` family |
| T4 | §9 | Auxiliary functions, operators `∂_j = b_n Y_j ∂/∂Y_j − b_j Y_n ∂/∂Y_n` (3.1), Lemma 3.1 | `Baker/AuxGen` | operators `∂_j` |
| T5 | §10, §22 | Set of multipowers, volume via Brunn–Minkowski (Prop. 22.1, Lemma 22.2) | — | Brunn–Minkowski (not in Mathlib) |
| T6 | §11–§12 | Scheme of continuation, choice of parameters, reduction to (12.2) | `Lemma6Numerics`, `Params` style | the numerics (longest part) |
| T7 | §13–§14 | Siegel's lemma, Bombieri–Vaaler type (Lemma 13.1 = ref. [8] Thm 3, Lemma 13.2), discriminant (Lemmas 14.1–14.2) | `Siegel.lean` (ineffective constant: **not** reusable as is) | explicit Siegel lemma |
| T8 | §15 | Initial auxiliary function: Lemmas 15.1–15.2 | `Baker/SiegelCh3`, `ValuesGen` | — |
| T9 | §16 | Interpolation formula, Lemma 16.1 (= ref. [1], Lemma 9.1) | `ApproxSchwarz*` | explicit form |
| T10 | §17 | Extrapolation of zeros (the inductive step in `s`) | `Baker/ExtrapCh3`, `Lemma6Step` | — |
| T11 | §18 | Division of the argument, Lemma 18.1 (Kummer, `p = 2`) | `KummerField.lean` | the Kummer lemma |
| T12 | §19 | Zero estimate: Proposition 19.1 (Wüstholz) ⇒ Proposition 19.2 (via Minkowski II, Prop. 4.1) | — | see `wuestholz.md` |
| T13 | §20 | Assembly: the small-`Ω` case, then Proposition 19.2 contradicts the inductive assumption | `Theorem31` | — |

## 2. Inputs from other papers (decision needed)

Already decided (2026-11-24): the Wüstholz multiplicity estimate is cited 📌
(`docs/archive/wuestholz.md`). [M] also relies on these external results:

| Input | Where used | Difficulty to prove | Recommendation |
|---|---|---|---|
| Wüstholz, Prop. 19.1 (or [M]'s Prop. 19.2 directly) | T12 | very hard (algebraic geometry) | 📌 cite; prefer citing Prop. 19.2, which is purely arithmetic |
| Prop. 5.2 = Matveev 1996 (ref. [11], Cor. 4): `max{d h(α), \|ln α\|} ≥ 8/(9 d ln(2.2 d))` for `deg α = d > 1` | (5.3), §21 | hard | 📌 cite |
| Matveev [5] Thm 6.2, Prop. 5.1 (products of extended heights) | (5.1), (5.2) | hard | 📌 cite |
| Minkowski's second theorem, Prop. 4.1 | T12, §4 | medium-large (classical, not in Mathlib) | prove (good Mathlib contribution); cite while T12 is open |
| Lemma 4.3 (= [8] Thm 2) and Lemma 4.4 | §7, §21 | medium | §21: Lemma 4.4 replaced by `cramer_reduction` (proved); Lemma 4.3 with (5.7) and Prop. 5.2 📌 cited as (21.5), `matveev_small_relations`. §7 (M6c): to decide |
| Siegel lemma, Lemma 13.1 (= [8] Thm 3; Bombieri–Vaaler, Vaaler's cube slicing) | T7 | hard (Vaaler's inequality) | decide at T7: cite Vaaler's inequality, prove the rest |
| Brunn–Minkowski, Prop. 22.1 | T5 | medium | prove or cite (classical) |
| Lemma 8.1 (= [13]) | T3 | medium | prove (close to `BinomialLcm`) |
| Lemmas 6.1, 14.1, 16.1 (from [1] = Matveev 1998) | T1, T7, T9 | easy–medium | prove |

Every cited statement gets its own file under `Matveev/Cited/`, a docstring with the exact source
and page, and a check against a second source where one exists.

## 3. Order of work

1. **M6a** (contract ⇐ Corollary 2.3). Small, and it validates the contract's constants first.
2. **M6b** (Corollary 2.3 ⇐ Theorem 2.1), with the §4–§5 inputs stated (cited ones 📌).
3. **M6c** in the order T1, T2, T3, T4, T9, T11 (pieces closest to M5 first), then T7, T8, T10,
   T5, T6, T12, T13.

The `sorry` count is the progress measure: after M6a there is one top-level `sorry`
(`matveev_cor23`); after M6b, Theorem 2.1 plus the cited inputs; at the end, only the 📌 inputs.
