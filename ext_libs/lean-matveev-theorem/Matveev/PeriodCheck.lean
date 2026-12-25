module

public import Matveev.PackedCheck

/-!
# The period check, in a form the kernel can evaluate

`check w M K c neg pos` is a `Bool` built from `ℕ` operations only, for the weights `−v` at `d`
(`(d, v) ∈ neg`) and `v` at `d` (`(d, v) ∈ pos`). If it is `true`, then
`c·[1 ≤ n < K] ≤ E(n)` for every `n < M` (`check_sound`), and `0 ≤ E(n)` for every `n`
(`check_nonneg`, by periodicity).

The theorems are about arbitrary lists, so that the elaborator never meets the large numbers; a
concrete check is evaluated with `decide +kernel`. Besides the bitwise test, `check` verifies that
the `d` divide `M`, that the weights are balanced, that the digits do not overflow, and the identity
(`hX` of `packed_sound`) that defines the packed number.
-/

@[expose] public section

open Finset

namespace Matveev

namespace PackedCheck

/-- `k x`. The recursor makes the kernel evaluate `x` first, so that `k` can use the value several
times. -/
def force {α : Type} (x : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ ↦ α) (k 0) (fun n _ ↦ k (Nat.succ n)) x

/-- `Σ_{j<q} 2^{sj}` if `q ≤ f`, by doubling:
`G(q) = G(q/2) (1 + 2^{s(q/2)}) + (q % 2) 2^{s(q-1)}`. -/
def geoAux (s f : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ) (fun _ ↦ 0) (fun _ ih q ↦ cond (Nat.beq q 0) 0
    (force (ih (Nat.div q 2)) fun g ↦
      Nat.add (Nat.add g (Nat.shiftLeft g (Nat.mul s (Nat.div q 2))))
        (Nat.mul (Nat.mod q 2) (Nat.pow 2 (Nat.mul s (Nat.sub q 1)))))) f

/-- `Σ_{j<M/d} B^{dj}`, `B = 2^{w+1}`. For `d ∣ M` it is `(B^M − 1)/(B^d − 1)`, but the external
checker `con-ron` runs out of memory on divisions by such large numbers. -/
def geo (w M d : ℕ) : ℕ :=
  geoAux (Nat.mul (Nat.succ w) d) (Nat.div M d) (Nat.div M d)

/-- `Σ v · geo d`. -/
def geoSum (w M : ℕ) (l : List (ℕ × ℕ)) : ℕ :=
  l.foldr (fun t r ↦ Nat.add (Nat.mul t.2 (geo w M t.1)) r) 0

/-- `Σ v · M/d`. -/
def quotSum (M : ℕ) (l : List (ℕ × ℕ)) : ℕ :=
  l.foldr (fun t r ↦ Nat.add (Nat.mul t.2 (Nat.div M t.1)) r) 0

/-- `Σ v`. -/
def valSum (l : List (ℕ × ℕ)) : ℕ := l.foldr (fun t r ↦ Nat.add t.2 r) 0

/-- All the `d` are positive divisors of `M`. -/
def divs (M : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  l.foldr (fun t r ↦ and (and (Nat.ble 1 t.1) (Nat.beq (Nat.mod M t.1) 0)) r) true

/-- `B^M − 1`. -/
def top (w M : ℕ) : ℕ := Nat.sub (Nat.pow 2 (Nat.mul (Nat.succ w) M)) 1

/-- `Σ_{n<M} 2^w B^n`. -/
def hi (w M : ℕ) : ℕ := Nat.mul (Nat.pow 2 w) (geo w M 1)

/-- `Σ_{1≤n<K} c B^n`. -/
def ind (w K c : ℕ) : ℕ := Nat.mul c (Nat.sub (geo w K 1) 1)

/-- The packed number. -/
def packed (w M K c : ℕ) (neg pos : List (ℕ × ℕ)) : ℕ :=
  Nat.sub (Nat.add (Nat.div (Nat.sub
    (Nat.add (geoSum w M neg) (Nat.mul (valSum neg) (top w M)))
    (Nat.add (geoSum w M pos) (Nat.mul (valSum pos) (top w M))))
      (Nat.sub (Nat.pow 2 (Nat.succ w)) 1)) (hi w M)) (ind w K c)

/-- The whole check, given the packed number `X`. -/
def checkAt (w M K c : ℕ) (neg pos : List (ℕ × ℕ)) (X : ℕ) : Bool :=
  and (and (and (divs M neg) (divs M pos)) (and (Nat.beq (quotSum M neg) (quotSum M pos))
    (and (Nat.ble (Nat.succ (Nat.add (Nat.add (valSum neg) (valSum pos)) c)) (Nat.pow 2 w))
      (and (Nat.ble 1 K) (Nat.ble K M)))))
  (and (Nat.beq
    (Nat.add (Nat.mul (Nat.sub (Nat.pow 2 (Nat.succ w)) 1) (Nat.add X (ind w K c)))
      (Nat.add (geoSum w M pos) (Nat.mul (valSum pos) (top w M))))
    (Nat.add (Nat.mul (Nat.sub (Nat.pow 2 (Nat.succ w)) 1) (hi w M))
      (Nat.add (geoSum w M neg) (Nat.mul (valSum neg) (top w M)))))
  (Nat.beq (Nat.land X (hi w M)) (hi w M)))

/-- The whole check. -/
def check (w M K c : ℕ) (neg pos : List (ℕ × ℕ)) : Bool :=
  force (packed w M K c neg pos) (checkAt w M K c neg pos)

/-- The weights: `−v` for `neg`, `v` for `pos`. -/
def weights (neg pos : List (ℕ × ℕ)) : List (ℕ × ℤ) :=
  neg.map (fun t ↦ (t.1, -(t.2 : ℤ))) ++ pos.map fun t ↦ (t.1, (t.2 : ℤ))

lemma force_eq {α : Type} (x : ℕ) (k : ℕ → α) : force x k = k x := by
  cases x <;> rfl

lemma geoAux_eq (s f : ℕ) : ∀ q ≤ f, geoAux s f q = ∑ j ∈ range q, 2 ^ (s * j) := by
  induction f with
  | zero => intro q hq; obtain rfl := Nat.le_zero.mp hq; rfl
  | succ f ih =>
    intro q hq
    have e : geoAux s (f + 1) q = cond (Nat.beq q 0) 0 (force (geoAux s f (q / 2)) fun g ↦
        g + g <<< (s * (q / 2)) + q % 2 * 2 ^ (s * (q - 1))) := rfl
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · rfl
    have hb : Nat.beq q 0 = false := by
      cases q with
      | zero => omega
      | succ n => rfl
    rw [e, hb, Bool.cond_false, force_eq, ih _ (by omega), Nat.shiftLeft_eq]
    have hdouble : ∑ j ∈ range (q / 2), 2 ^ (s * j) +
        (∑ j ∈ range (q / 2), 2 ^ (s * j)) * 2 ^ (s * (q / 2)) =
          ∑ j ∈ range (q / 2 + q / 2), 2 ^ (s * j) := by
      rw [sum_range_add, sum_mul]
      congr 1
      refine sum_congr rfl fun j _ ↦ ?_
      rw [← pow_add]
      congr 1
      ring
    rw [hdouble]
    rcases Nat.mod_two_eq_zero_or_one q with h | h
    · rw [h, zero_mul, add_zero, show q / 2 + q / 2 = q by omega]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq0
      rw [h, one_mul, show (m + 1) / 2 + (m + 1) / 2 = m by omega, Nat.add_sub_cancel,
        sum_range_succ]

lemma geo_eq (w M d : ℕ) :
    geo w M d = ∑ j ∈ range (M / d), (2 ^ (w + 1)) ^ (d * j) := by
  change geoAux ((w + 1) * d) (M / d) (M / d) = _
  rw [geoAux_eq _ _ _ le_rfl]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← pow_mul, mul_assoc]

lemma divs_iff {M : ℕ} {l : List (ℕ × ℕ)} (h : divs M l = true) :
    ∀ t ∈ l, 0 < t.1 ∧ t.1 ∣ M := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [divs, List.foldr_cons, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨Nat.le_of_ble_eq_true h1, Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h2)⟩
    · exact ih h3 s hs

lemma geoSum_eq (w : ℕ) {M : ℕ} {l : List (ℕ × ℕ)} (hl : ∀ t ∈ l, 0 < t.1 ∧ t.1 ∣ M) :
    ((geoSum w M l : ℕ) : ℤ) = (l.map fun t ↦
      (t.2 : ℤ) * ∑ j ∈ range (M / t.1), ((2 : ℤ) ^ (w + 1)) ^ (t.1 * j)).sum := by
  induction l with
  | nil => simp [geoSum]
  | cons t l ih =>
    have h1 := ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
    obtain ⟨hd, hdvd⟩ := hl t List.mem_cons_self
    have e : geoSum w M (t :: l) = t.2 * geo w M t.1 + geoSum w M l := rfl
    rw [e, Nat.cast_add, Nat.cast_mul, h1, geo_eq]
    simp

lemma quotSum_eq (M : ℕ) (l : List (ℕ × ℕ)) :
    ((quotSum M l : ℕ) : ℤ) = (l.map fun t ↦ (t.2 : ℤ) * ((M / t.1 : ℕ) : ℤ)).sum := by
  induction l with
  | nil => simp [quotSum]
  | cons t l ih =>
    have e : quotSum M (t :: l) = t.2 * (M / t.1) + quotSum M l := rfl
    rw [e, Nat.cast_add, Nat.cast_mul, ih]
    simp

lemma valSum_eq (l : List (ℕ × ℕ)) : ((valSum l : ℕ) : ℤ) = (l.map fun t ↦ (t.2 : ℤ)).sum := by
  induction l with
  | nil => simp [valSum]
  | cons t l ih =>
    have e : valSum (t :: l) = t.2 + valSum l := rfl
    rw [e, Nat.cast_add, ih]
    simp

lemma sum_map_neg' {α : Type*} (l : List α) (f : α → ℤ) :
    (l.map fun t ↦ -f t).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- Sums over the weights. -/
lemma sum_weights (neg pos : List (ℕ × ℕ)) (g : ℕ → ℤ) :
    ((weights neg pos).map fun t ↦ t.2 * g t.1).sum =
      (pos.map fun t ↦ (t.2 : ℤ) * g t.1).sum - (neg.map fun t ↦ (t.2 : ℤ) * g t.1).sum := by
  rw [weights, List.map_append, List.sum_append, List.map_map, List.map_map]
  have e : (neg.map ((fun t : ℕ × ℤ ↦ t.2 * g t.1) ∘ fun t ↦ (t.1, -(t.2 : ℤ)))).sum =
      -(neg.map fun t ↦ (t.2 : ℤ) * g t.1).sum := by
    rw [← sum_map_neg']
    congr 2
    funext t
    simp
  rw [e]
  simp only [Function.comp_def]
  ring

lemma check_eq (w M K c : ℕ) (neg pos : List (ℕ × ℕ)) :
    check w M K c neg pos = checkAt w M K c neg pos (packed w M K c neg pos) := force_eq _ _

lemma checkAt_sound {w M K c : ℕ} {neg pos : List (ℕ × ℕ)} {X : ℕ}
    (h : checkAt w M K c neg pos X = true) :
    (∀ t ∈ weights neg pos, 0 < t.1 ∧ t.1 ∣ M) ∧
      ((weights neg pos).map fun t ↦ t.2 * ((M / t.1 : ℕ) : ℤ)).sum = 0 ∧ 0 < M ∧
      ∀ n < M, ((if 1 ≤ n ∧ n < K then c else 0 : ℕ) : ℤ) ≤ E (weights neg pos) n := by
  simp only [checkAt, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hn, hp⟩, hbal, hsize, hK1, hKM⟩, hX, hland⟩ := h
  replace hn := divs_iff hn
  replace hp := divs_iff hp
  replace hbal := Nat.eq_of_beq_eq_true hbal
  replace hsize := Nat.le_of_ble_eq_true hsize
  replace hK1 := Nat.le_of_ble_eq_true hK1
  replace hKM := Nat.le_of_ble_eq_true hKM
  replace hX := Nat.eq_of_beq_eq_true hX
  replace hland := Nat.eq_of_beq_eq_true hland
  have hM : 0 < M := by omega
  have hl : ∀ t ∈ weights neg pos, 0 < t.1 ∧ t.1 ∣ M := by
    intro t ht
    rw [weights, List.mem_append, List.mem_map, List.mem_map] at ht
    rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · exact hn s hs
    · exact hp s hs
  have hbal' : ((weights neg pos).map fun t ↦ t.2 * ((M / t.1 : ℕ) : ℤ)).sum = 0 := by
    rw [sum_weights neg pos fun d ↦ ((M / d : ℕ) : ℤ), ← quotSum_eq, ← quotSum_eq, hbal, sub_self]
  refine ⟨hl, hbal', hM, fun n hn' ↦ ?_⟩
  -- the size condition
  have habs : ((weights neg pos).map fun t ↦ |t.2|).sum = (valSum neg + valSum pos : ℕ) := by
    rw [weights, List.map_append, List.sum_append, List.map_map, List.map_map, Nat.cast_add,
      valSum_eq, valSum_eq]
    congr 1
    · congr 2; funext t; simp
    · congr 2; funext t; simp
  have hsum : ((weights neg pos).map Prod.snd).sum = (valSum pos : ℤ) - valSum neg := by
    have e := sum_weights neg pos fun _ ↦ 1
    simp only [mul_one] at e
    rw [valSum_eq, valSum_eq, ← e]
  set b : ℕ → ℕ := fun n ↦ if 1 ≤ n ∧ n < K then c else 0 with hb
  -- the packed constants
  have hB : 2 ≤ 2 ^ (w + 1) := le_self_pow₀ (by norm_num) (Nat.succ_ne_zero w)
  have hgeo : ∀ N, geo w N 1 = ∑ j ∈ range N, (2 ^ (w + 1)) ^ j := fun N ↦ by
    have := geo_eq w N 1
    simpa using this
  have hhi : hi w M = pack (2 ^ (w + 1)) M fun _ ↦ 2 ^ w := by
    change 2 ^ w * geo w M 1 = _
    rw [hgeo, pack, mul_sum]
  have hind : ind w K c = pack (2 ^ (w + 1)) M b := by
    change c * (geo w K 1 - 1) = _
    have h1 : pack (2 ^ (w + 1)) M b = ∑ n ∈ range K, b n * (2 ^ (w + 1)) ^ n := by
      rw [pack]
      refine (sum_subset (range_subset_range.mpr hKM) fun n _ hn ↦ ?_).symm
      have : ¬(1 ≤ n ∧ n < K) := fun h ↦ hn (mem_range.mpr h.2)
      simp [hb, this]
    rw [h1, hgeo]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hK1
    have e0 : b 0 = 0 := by simp [hb]
    rw [hk, sum_range_succ', sum_range_succ', pow_zero, Nat.add_sub_cancel, mul_sum, e0, zero_mul,
      add_zero]
    refine sum_congr rfl fun i hi ↦ ?_
    have : 1 ≤ i + 1 ∧ i + 1 < K := by have := mem_range.mp hi; omega
    simp only [hb]
    rw [ite_eq_left this]
  refine packed_sound (w := w) hM hl hbal' b (c := c) (fun n ↦ ?_) ?_ (X := X) ?_ ?_ hn'
  · simp only [hb]; split_ifs <;> omega
  · rw [habs]
    have hs : valSum neg + valSum pos + c < 2 ^ w := hsize
    exact_mod_cast hs
  · have h1 : (2 ^ (w + 1) - 1) * (X + ind w K c) + (geoSum w M pos + valSum pos * top w M) =
        (2 ^ (w + 1) - 1) * hi w M + (geoSum w M neg + valSum neg * top w M) := hX
    have ht : ((top w M : ℕ) : ℤ) = ((2 : ℤ) ^ (w + 1)) ^ M - 1 := by
      change ((2 ^ ((w + 1) * M) - 1 : ℕ) : ℤ) = _
      rw [Nat.cast_sub Nat.one_le_two_pow, ← pow_mul]
      push_cast
      ring
    have hZ := congrArg (fun x : ℕ ↦ (x : ℤ)) h1
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 ^ (w + 1)), Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one, ht] at hZ
    have hS := sum_weights neg pos fun d ↦ ∑ j ∈ range (M / d), ((2 : ℤ) ^ (w + 1)) ^ (d * j)
    rw [← geoSum_eq w hn, ← geoSum_eq w hp] at hS
    rw [hS, hsum, ← hind, ← hhi]
    linear_combination hZ
  · rw [← hhi]; exact hland

/-- **Soundness of the period check** on one period. -/
theorem check_sound {w M K c : ℕ} {neg pos : List (ℕ × ℕ)} (h : check w M K c neg pos = true)
    {n : ℕ} (hn : n < M) :
    ((if 1 ≤ n ∧ n < K then c else 0 : ℕ) : ℤ) ≤ E (weights neg pos) n :=
  (checkAt_sound (check_eq w M K c neg pos ▸ h)).2.2.2 n hn

lemma E_mod {l : List (ℕ × ℤ)} {M : ℕ} (hl : ∀ t ∈ l, 0 < t.1 ∧ t.1 ∣ M)
    (hbal : (l.map fun t ↦ t.2 * ((M / t.1 : ℕ) : ℤ)).sum = 0) (n : ℕ) :
    E l n = E l (n % M) := by
  have key : ∀ l : List (ℕ × ℤ), (∀ t ∈ l, 0 < t.1 ∧ t.1 ∣ M) → E l n =
      E l (n % M) + (n / M : ℕ) * (l.map fun t ↦ t.2 * ((M / t.1 : ℕ) : ℤ)).sum := by
    intro l
    induction l with
    | nil => simp [E]
    | cons t l ih =>
      intro hl
      have h1 := ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
      obtain ⟨hd, q, hq⟩ := hl t List.mem_cons_self
      have hMd : M / t.1 = q := by rw [hq]; exact Nat.mul_div_cancel_left q hd
      have e : n / t.1 = n % M / t.1 + n / M * q := by
        conv_lhs => rw [← Nat.mod_add_div n M]
        rw [show n % M + M * (n / M) = n % M + t.1 * (n / M * q) by
          conv_lhs => rw [show M * (n / M) = t.1 * q * (n / M) by rw [← hq]]
          ring]
        exact Nat.add_mul_div_left _ _ hd
      simp only [E, List.map_cons, List.sum_cons] at h1 ⊢
      rw [h1, hMd, e]
      push_cast
      ring
  rw [key l hl, hbal, mul_zero, add_zero]

/-- **Soundness of the period check** for every `n`. -/
theorem check_nonneg {w M K c : ℕ} {neg pos : List (ℕ × ℕ)} (h : check w M K c neg pos = true)
    (n : ℕ) : 0 ≤ E (weights neg pos) n := by
  obtain ⟨hl, hbal, hM, hE⟩ := checkAt_sound (check_eq w M K c neg pos ▸ h)
  rw [E_mod hl hbal]
  exact (Int.natCast_nonneg _).trans (hE _ (Nat.mod_lt n hM))

end PackedCheck

end Matveev
