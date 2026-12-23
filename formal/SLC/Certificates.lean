import SLC.Coding

/-! A primitive-recursive bound on encoded witnesses for each finite horizon.
The bound is solely for the hierarchy proof. -/

namespace SLC.Coding

open Finset

def rad (p : Input) (z : ℕ) : ℕ :=
  p.2.2.2.2 + (p.1 * (p.2.2.1 * (z+1)) + p.1 * (p.2.2.2.1 * (z+1)))

def size (p : Input) (z n : ℕ) : ℕ :=
  2^((2 * rad p z + 1)^(n * p.2.1) + 1) + z

def limit (p : Input) (z n : ℕ) : ℕ :=
  cap (cap (Nat.pair (size p z n) (size p z n)) p.1) n + 1

private theorem dot_le {d : ℕ} {x : Vec d} {m : ℕ} (a i : ℕ)
    (hx : ∀ j, (x j).natAbs ≤ m) : (dot (pick a i) x).natAbs ≤ d * (a * m) := by
  rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin d, ((a * m : ℕ) : ℤ) := by
      refine sum_le_sum fun j _ => ?_
      rw [← Int.natCast_natAbs, Nat.cast_le, Int.natAbs_mul]
      exact Nat.mul_le_mul ((entry_le _ _).trans (pick_le _ _)) (hx j)
    _ = _ := by simp

private theorem lhs_le (p : Input) (z : ℕ) {x y : Vec p.1}
    (hx : ∀ j, (x j).natAbs ≤ z+1) (hy : ∀ j, (y j).natAbs ≤ z+1) (i : Fin p.2.1) :
    ((system p).lhs i (x,y)).natAbs ≤ p.1 * (p.2.2.1 * (z+1)) + p.1 * (p.2.2.2.1 * (z+1)) :=
  (Int.natAbs_add_le _ _).trans
    (Nat.add_le_add (dot_le _ i.val hx) (dot_le _ i.val hy))

private theorem rad_le (p : Input) (z n : ℕ) :
    Feasibility.radius ((system p).unroll n) ((system p).bound (vec p.1 z) n) ≤ rad p z := by
  have hz (j : Fin p.1) : (vec p.1 z j).natAbs ≤ z+1 := (entry_le z j.val).trans (by omega)
  apply max_le
  · apply Finset.sup_le
    rintro ⟨t,i⟩ _
    exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (entry_le _ i.val) (lhs_le p z hz hz i))
  · apply Finset.sup_le
    rintro ⟨⟨t,i⟩, b⟩ _
    have hd (k : ℕ) (j : Fin p.1) :
        (Rows.disp n (Feasibility.digit b) k j).natAbs ≤ z+1 := by
      cases k with
      | zero => simp [Rows.disp]
      | succ k =>
        simp only [Rows.disp, Feasibility.digit]
        split_ifs <;> simp
    exact (lhs_le p z (hd t) (hd (t.val+1)) i).trans (Nat.le_add_left _ _)

theorem bounded_path (p : Input) (z n : ℕ)
    (h : PathFrom (system p).Step (vec p.1 z) n) :
    ∃ x : ℕ → Vec p.1, x 0 = vec p.1 z ∧
      (∀ t < n, (system p).Step (x t) (x (t+1))) ∧
      ∀ t j, (x t j).natAbs ≤ size p z n := by
  let P := system p
  let v := vec p.1 z
  have ht := (P.test_iff v n).mpr h
  unfold Rows.test Feasibility.check at ht
  obtain ⟨u, hu, small⟩ := Feasibility.small_solution _ ht
  let a := Rows.disp n u
  let c := fun _ : ℕ => v
  refine ⟨a + c, by simp [a, c, Rows.disp, v], ?_, ?_⟩
  · intro t htn i
    change P.rhs i ≤ P.val (a+c) t i
    rw [P.val_add]
    exact sub_le_iff_le_add.mp (hu (⟨t,htn⟩, i))
  · intro t j
    have mag (i : Fin n × Fin p.1) :
        (u i).natAbs ≤ 2 ^ ((2 * rad p z + 1)^(n * p.2.1) + 1) := by
      refine (small i).le.trans (Nat.pow_le_pow_right (by decide) ?_)
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      exact Nat.succ_le_succ (Nat.pow_le_pow_left
        (Nat.succ_le_succ (Nat.mul_le_mul_left 2 (rad_le p z n))) _)
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ (entry_le z j.val))
    change (a t j).natAbs ≤ _
    cases t with
    | zero => simp [a, Rows.disp]
    | succ t =>
      simp only [a, Rows.disp]
      split
      · exact mag _
      · simp

def stateCode (z w t : ℕ) : ℕ := Nat.casesOn t z (pick w)

def evalDot (d a u : ℕ) : ℤ := ∑ i ∈ range d, entry a i * entry u i

theorem evalDot_eq (d a u : ℕ) : evalDot d a u = dot a (vec d u) :=
  (Fin.sum_univ_eq_sum_range (fun j => entry a j * entry u j) d).symm

def valid (p : Input) (z n w : ℕ) : Prop :=
  ∀ t < n, ∀ i < p.2.1, entry p.2.2.2.2 i ≤
    evalDot p.1 (pick p.2.2.1 i) (stateCode z w t) +
    evalDot p.1 (pick p.2.2.2.1 i) (pick w t)

theorem valid_iff (p : Input) (z n w : ℕ) :
    valid p z n w ↔ ∀ t < n, (system p).Step
      (vec p.1 (stateCode z w t)) (vec p.1 (stateCode z w (t+1))) := by
  unfold valid
  simp only [evalDot_eq]
  exact ⟨fun h t ht i => h t ht i i.isLt, fun h t ht i hi => h t ht ⟨i,hi⟩⟩

def cert (p : Input) (z n : ℕ) : Prop := ∃ w < limit p z n, valid p z n w

theorem cert_iff (p : Input) (z n : ℕ) :
    cert p z n ↔ PathFrom (system p).Step (vec p.1 z) n := by
  constructor
  · rintro ⟨w, _, hw⟩
    exact ⟨fun t => vec _ (stateCode z w t), rfl, (valid_iff p z n w).mp hw⟩
  intro h
  obtain ⟨x, hx, good, small⟩ := bounded_path p z n h
  let w := pack n fun i => vecCode (x (i+1))
  have hv (t : ℕ) (ht : t ≤ n) : vec p.1 (stateCode z w t) = x t := by
    cases t with
    | zero => exact hx.symm
    | succ t =>
      change vec p.1 (pick w t) = _
      unfold w
      rw [unpack _ _ _ (by omega), vec_code]
  refine ⟨w, Nat.lt_succ_of_le (pack_le _ n _ (fun i _ => vecCode_le (small (i+1)))),
    (valid_iff p z n w).mpr ?_⟩
  intro t ht
  rw [hv t ht.le, hv (t+1) ht]
  exact good t ht

end SLC.Coding
