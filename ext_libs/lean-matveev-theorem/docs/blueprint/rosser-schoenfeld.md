# The Rosser–Schoenfeld bound

✅ Proved 2026-11-30: `rosser_schoenfeld_psi`, `ψ(n) ≤ 1.03883 n`
(`Matveev/Cited/RosserSchoenfeld.lean`), with the standard axioms only.

## Existing proof

[teorth/IEANTN](https://github.com/teorth/IEANTN), `RosserSchoenfeld1962.v1` (Apache-2.0; solution by
Akula, a port of `RS_prime.theorem_12` from hakonlonmo's PNT+ fork). The verification run of
2026-11-02 succeeded. We read it; we did not build it.

* `0 < x ≤ 500000`: kernel-checked tables (about 4.3 MB).
* `x ≥ 500000`: `ψ(x) ≤ 1.021 x + ψ(x/60)`, from a Chebyshev-type weight function `w` on 134
  divisors of `360360`, with `Σ w(d)/d = 0` and `E(y) = Σ w(d)⌊y/d⌋ ≥ 0`, `≥ 1` on `[1, 60)`. The
  period check is another 1.1 MB of tables. Then strong induction.
* The rest is about 60 KB. LeanCert is imported by two files (`Small`, `KernelLogs`), for `x ≤ 600` and
  for six logarithms.

## Options

* **A. Depend on it.** It is on Lean v4.34.0-rc2 and we are on v4.36.0. It also brings LeanCert and
  IEANTN as dependencies. Not recommended.
* **B. Vendor a port.** 5.5 MB, of which 5.4 MB are tables, and memory intensive to build.
* **C. Our own proof, with their weights (credited).** Replace the tables by computation. Recommended.

## How C was done

1. **Finite part, `n ≤ 524288`.** ✅ **Done** (2026-11-30, `Matveev/PsiFinite.lean`, `PsiTable.lean`).
   * `n ≤ 1024`: `ψ(n) = log lcm(1, …, n)`, compared as `L^k ≤ 2^u` (`k = 8`, and `k = 512` at `n = 113`).
   * Above: in a block `(a, a + 2^j]` multiply the `n` with `gcd(n, A) = 1`, `A` the product of the primes
     `≤ 724`. Every prime is kept, so this bounds `θ`. The state is an integer `U`, `64 θ(a) ≤ U log 2`.
     Costa-Pereira (Mathlib) bounds `ψ − θ`.
   * 129 chunks of at most 4096 integers, 768 pairs of small numbers (37 KB); 40 s and 1.8 GB.
   * Controls: a too small `u`, a wrong root and a truncated list are rejected.
   * ⚠ **The kernel does not accelerate `Nat.log2`**; it takes one step per bit. That made the first
     version 30 times slower, and explains a test that reached 10 GB. Compare `Q^64 ≤ 2^u` instead.
   * Stripping whole blocks by `gcd(∏ n, A^k)` does **not** work: `2p` leaves `p`.
2. **Recurrence.** ✅ **Done** (2026-11-30, `Matveev/PsiRecurrence.lean`). `psi_recurrence`: for
   `N ≥ 360360`, `ψ(N) ≤ ψ(N/60) + 1.0156 N + 169.2 (log N + 1)`. `psi_le_of_finite`: the bound for
   `n ≤ 500000` implies it for all `n`. The factorial bounds are Mathlib's (`sum_log_le`, `le_sum_log`),
   with the uniform error `log N + 1`. That needs the start 500000; the finer error `log(x/d) + 1` would
   allow about 300000, which is not worth the trouble if step 1 reaches 500000.
3. **Period check**, `[1 ≤ n < 60] ≤ E(n)` for `n < 360360`. ✅ **Works** (tested 2026-11-30). Pack all
   `E(n) + 2^29 − b(n)` into one number with 30 bits for each `n` (10.8 Mbit). The geometric sums give it in
   closed form with one big division per weight, and one `&&&` tests all the signs.
   * `decide +kernel`: 7 s and 700 MB, no tables. Run outside the project, without Mathlib.
   * Controls: `n < 61` is rejected, and so are two balanced lists of wrong weights. An **unbalanced**
     wrong list passes the bitwise test, but fails the separate balance check, so both are needed.
   * ✅ The soundness theorem is proved: `Matveev/PackedCheck.lean`, `packed_sound` (standard axioms).
   * ✅ **Done end to end** (2026-11-30): `Matveev/PeriodCheck.lean` (`check_sound`, `check_nonneg`, for any
     list) and `Matveev/RS12Weights.lean` (`E_nonneg`, `le_E`). The file with the weights takes 11 s and
     1.5 GB. Five false controls are rejected through the real theorem: `n < 61`, an unbalanced list,
     two balanced wrong lists, and a list with a non-divisor.
   * **Changed 2026-12-22:** the geometric sums are computed by doubling (`geoAux`), not by division, because the
     external checker `con-ron` ran out of memory on the divisions. It now takes 4.4 s and 2.3 GB there. Controls repeated:
     `n < 61`, an unbalanced list, two balanced wrong lists and a non-divisor are rejected; a brute-force
     computation over the whole period agrees.

Nothing is left.

## Provenance

* From others: the bound (Rosser–Schoenfeld); the strategy, the weights and the recurrence
  `ψ(x) ≤ 1.021 x + ψ(x/60)` (IEANTN `RosserSchoenfeld1962.v1` by Akula, from hakonlonmo's PNT+ fork; the
  method goes back to Chebyshev); Mathlib. The weights are in `Matveev/RS12Weights.lean`, with
  their notice, source commit and the list of changes.
* Ours: the packed period check and its soundness proof, the table-free filter for small `n`, and the
  Lean proofs of the recurrence and the induction (written without using theirs; the start 500000 is
  the same as theirs). No search for earlier uses of these ideas was made, and we
  claim no novelty.
