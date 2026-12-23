import SLC.Source
import SLC.FinitePath
import Mathlib.Tactic.Linarith

/-!
# An encoding with variable dimensions

A sequence uses iterated pairing of naturals (zero pads the tail). Integers
are differences of two naturals. The finite tuple of input codes is
(dimension, row count, A, B, h). All codes denote systems, including
systems with no rows or no coordinates.
-/

namespace SLC.Coding

abbrev Input := ℕ × ℕ × ℕ × ℕ × ℕ

def pick (u i : ℕ) : ℕ := (((fun t : ℕ => t.unpair.2)^[i] u).unpair).1

def signed (u : ℕ) : ℤ := (u.unpair.1 : ℤ) - u.unpair.2

def entry (u i : ℕ) := signed (pick u i)

def pack : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => Nat.pair (f 0) (pack n (fun j => f (j+1)))

def cap (m n : ℕ) := Nat.rec (motive := fun _ => ℕ) 0 (fun _ x => Nat.pair m x) n

theorem unpack (n : ℕ) (f : ℕ → ℕ) (i : ℕ) (hi : i < n) :
    pick (pack n f) i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [pick, pack]
    | succ i =>
      simp only [pick, pack, Function.iterate_succ_apply, Nat.unpair_pair]
      exact ih (fun j => f (j+1)) i (by omega)

theorem pick_le (u i : ℕ) : pick u i ≤ u := by
  induction i generalizing u with
  | zero => exact Nat.unpair_left_le _
  | succ i ih =>
    simp only [pick, Function.iterate_succ_apply]
    exact (ih _).trans (Nat.unpair_right_le u)

theorem entry_le (u i : ℕ) : (entry u i).natAbs ≤ u := by
  have := pick_le u i
  have := Nat.unpair_left_le (pick u i)
  have := Nat.unpair_right_le (pick u i)
  unfold entry signed
  omega

private theorem pair_mono {a b c d : ℕ} (h : a ≤ c) (g : b ≤ d) :
    Nat.pair a b ≤ Nat.pair c d := by
  apply le_trans (b := Nat.pair c b)
  · rcases h.eq_or_lt with rfl|t
    · exact le_rfl
    · exact (Nat.pair_lt_pair_left _ t).le
  · rcases g.eq_or_lt with rfl|t
    · exact le_rfl
    · exact (Nat.pair_lt_pair_right _ t).le

theorem pack_le (m n : ℕ) (f : ℕ → ℕ) (h : ∀ i < n, f i ≤ m) :
    pack n f ≤ cap m n := by
  induction n generalizing f with
  | zero => exact le_rfl
  | succ n ih =>
    exact pair_mono (h 0 (by omega)) (ih _ (fun i hi => h (i+1) (by omega)))

def vec (d u : ℕ) : Vec d := fun j => entry u j.val

def vecCode {d : ℕ} (x : Vec d) : ℕ :=
  pack d fun i =>
    if a : i < d then Nat.pair (x ⟨i,a⟩).toNat (-(x ⟨i,a⟩)).toNat else 0

theorem vec_code {d : ℕ} (x : Vec d) : vec d (vecCode x) = x := by
  funext j
  unfold vec entry vecCode signed
  rw [unpack _ _ _ j.isLt, dif_pos j.isLt, Nat.unpair_pair]
  change (↑(x j).toNat : ℤ) - ↑(-x j).toNat = x j
  omega

theorem vecCode_le {d : ℕ} {x : Vec d} {m : ℕ} (h : ∀ j, (x j).natAbs ≤ m) :
    vecCode x ≤ cap (Nat.pair m m) d := by
  apply pack_le
  intro i hi
  rw [dif_pos hi]
  have := h ⟨i,hi⟩
  exact pair_mono (by omega) (by omega)

def dot {d : ℕ} (a : ℕ) (x : Vec d) : ℤ :=
  ∑ i : Fin d, entry a i.val * x i

def system (p : Input) : Rows p.1 p.2.1 where
  rhs := vec _ p.2.2.2.2
  lhs := fun i =>
    { toFun := fun q => dot (pick p.2.2.1 i.val) q.1 + dot (pick p.2.2.2.1 i.val) q.2
      map_zero' := by simp [dot]
      map_add' := by
        intro a b
        simp only [dot, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        omega }

def matrixCode {d r : ℕ} (A : Fin r → Vec d) : ℕ :=
  pack r fun i => if a : i < r then vecCode (A ⟨i,a⟩) else 0

theorem matrix_code {d r : ℕ} (A : Fin r → Vec d) (i : Fin r) :
    vec d (pick (matrixCode A) i.val) = A i := by
  unfold matrixCode
  rw [unpack _ _ _ i.isLt, dif_pos i.isLt, vec_code]

def encode {d r : ℕ} (A B : Fin r → Vec d) (h : Vec r) : Input :=
  (d, r, matrixCode A, matrixCode B, vecCode h)

theorem encode_iff {d r : ℕ} (A B : Fin r → Vec d) (h : Vec r) (x y : Vec d) :
    (system (encode A B h)).Step x y ↔
    ∀ i, h i ≤ (∑ j, A i j * x j) + ∑ j, B i j * y j := by
  apply forall_congr'
  intro i
  change vec r (vecCode h) i ≤ (∑ j, vec d (pick (matrixCode A) i.val) j * x j) +
    (∑ j, vec d (pick (matrixCode B) i.val) j * y j) ↔ _
  rw [vec_code, matrix_code, matrix_code]

end SLC.Coding
