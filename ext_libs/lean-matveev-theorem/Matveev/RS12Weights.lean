/-
The list of weights in this file is
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors of the list: Akula, PNT+ contributors

Source: https://github.com/teorth/IEANTN, commit 6664139ccebea21ecdb9bd94539fc75d77564794,
`Solutions/RosserSchoenfeld1962.v1/RS12/Weights.lean` (`factorialWeights`), a port of hakonlonmo's
fork of PrimeNumberTheoremAnd.
Changes: the list is split by sign, into `(d, |weight|)`. The rest of this file is new.
-/
module

public import Matveev.PeriodCheck

/-!
# The weights for the Rosser–Schoenfeld bound, and their period check

The weights `w(d)` (times `10⁶`) on divisors of `360360` are due to the authors named above. Here
`[1 ≤ n < 60]·10⁶ ≤ Σ w(d)⌊n/d⌋` for all `n < 360360`, and the sum is `≥ 0` for all `n`. The source
checks this with tables; here `PeriodCheck.check` is evaluated by the kernel (`decide +kernel`).
-/

@[expose] public section

namespace Matveev

namespace RS12

open PackedCheck

/-- The negative weights, as `(d, −w(d)·10⁶)`. -/
def neg : List (ℕ × ℕ) := [
  (2, 1000000), (3, 1000000), (5, 1000000), (7, 1000000), (11, 1000000), (13, 1000000),
  (18, 1000000), (20, 1000000), (24, 1000000), (30, 2000000), (42, 2000000), (44, 1000000),
  (63, 1000000), (70, 2000000), (78, 205578), (84, 277734), (104, 794422), (105, 2205578),
  (110, 2402378), (130, 2000000), (154, 219841), (156, 574581), (165, 1000000), (180, 483312),
  (182, 2000000), (195, 394321), (198, 1811257), (231, 2000000), (234, 196800), (252, 2722266),
  (273, 2205578), (286, 987431), (360, 1402378), (385, 718645), (420, 108788), (429, 819056),
  (440, 3277734), (455, 2000000), (495, 75412), (616, 1466477), (630, 4296847), (660, 2519652),
  (840, 2562012), (1001, 3172687), (1092, 1939152), (1540, 2707420), (1560, 1955096),
  (1638, 523470), (2145, 701158), (2310, 597013), (2730, 3063059), (2772, 43821), (3640, 2616536),
  (3960, 1589734), (4095, 298593), (4290, 1006349), (6006, 1836980), (6435, 234346),
  (6552, 434282), (12870, 428428), (18018, 870478), (20020, 587950), (27720, 1220010),
  (40040, 1327486), (45045, 1373945), (72072, 1595971), (120120, 1522774), (180180, 1088091),
  (360360, 3387801)]

/-- The positive weights, as `(d, w(d)·10⁶)`. -/
def pos : List (ℕ × ℕ) := [
  (1, 1000000), (6, 1000000), (10, 1000000), (14, 1000000), (15, 1000000), (21, 1000000),
  (22, 1000000), (26, 1000000), (35, 1000000), (36, 1000000), (39, 205578), (40, 794422),
  (55, 1000000), (65, 1000000), (88, 483312), (90, 1000000), (91, 2000000), (99, 1000000),
  (117, 311110), (120, 1091269), (126, 3000000), (140, 386522), (143, 1613478), (168, 1277734),
  (210, 5205578), (220, 3402378), (260, 1000000), (264, 516688), (280, 193009), (308, 219841),
  (312, 1369003), (315, 1205578), (330, 2607957), (390, 732601), (396, 191622), (462, 2588360),
  (468, 1000000), (504, 487053), (520, 1000000), (546, 4234004), (572, 373953), (585, 155368),
  (693, 1000000), (728, 1794422), (770, 1066094), (780, 1236301), (792, 619635), (819, 894468),
  (910, 1101056), (924, 264640), (1155, 633527), (1260, 1502425), (1287, 1063371), (1320, 929259),
  (1365, 1805477), (1386, 45745), (1430, 848487), (1980, 73427), (2002, 3207271), (2520, 218627),
  (2574, 91909), (3080, 1167780), (3465, 427269), (8008, 177542), (10920, 2466174)]

/-- The kernel evaluates the whole check. -/
theorem check_weights : check 29 360360 60 1000000 neg pos = true := by decide +kernel

/-- `0 ≤ Σ w(d)⌊n/d⌋`. -/
theorem E_nonneg (n : ℕ) : 0 ≤ E (weights neg pos) n := check_nonneg check_weights n

/-- `10⁶ ≤ Σ w(d)⌊n/d⌋·10⁶` for `1 ≤ n < 60`. -/
theorem le_E {n : ℕ} (h1 : 1 ≤ n) (h60 : n < 60) : 1000000 ≤ E (weights neg pos) n := by
  have h := check_sound check_weights (show n < 360360 by omega)
  rw [ite_eq_left ⟨h1, h60⟩] at h
  exact_mod_cast h

end RS12

end Matveev
