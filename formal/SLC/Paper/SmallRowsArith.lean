import SLC.Paper.SmallRowsNumbering

/-!
# Primitive recursion for signed entries and variable-length tuples

The integer interface below uses Mathlib's even/odd encoding. The
resulting tuples use SLC.Coding, whose signed values are differences of
two naturals.
-/

namespace RC3.SmallRows.PR
open Primrec SLC SLC.Coding

variable {α : Type} [Primcodable α]

private theorem code_pos (n : ℕ) : Encodable.encode (Int.ofNat n) = 2*n := rfl
private theorem code_neg (n : ℕ) : Encodable.encode (Int.negSucc n) = 2*n+1 := rfl

theorem pos : Primrec fun z : ℤ => z.toNat := by
  have h : Primrec (@Encodable.encode ℤ _) := Primrec.encode
  apply (Primrec.ite (Primrec.eq.comp (nat_mod.comp h (const 2)) (const 0))
    (nat_div.comp h (const 2)) (const 0)).of_eq
  rintro (n|n)
  · rw [code_pos,Int.ofNat_eq_natCast]
    split <;> omega
  · rw [code_neg]
    split <;> omega

theorem neg : Primrec fun z : ℤ => (-z).toNat := by
  have h : Primrec (@Encodable.encode ℤ _) := Primrec.encode
  apply (Primrec.ite (Primrec.eq.comp (nat_mod.comp h (const 2)) (const 0))
    (const 0) (succ.comp (nat_div.comp h (const 2)))).of_eq
  rintro (n|n)
  · rw [code_pos,Int.ofNat_eq_natCast]
    split <;> omega
  · rw [code_neg]
    split <;> omega

theorem diff {f : α → ℤ} {g h : α → ℕ}
    (hg : Primrec g) (hh : Primrec h) (he : ∀ x, f x = (g x : ℤ) - h x) :
    Primrec f := by
  apply encode_iff.mp
  apply (Primrec.ite (nat_le.comp hh hg)
    (nat_mul.comp (const 2) (nat_sub.comp hg hh))
    (nat_sub.comp (nat_mul.comp (const 2) (nat_sub.comp hh hg)) (const 1))).of_eq
  intro x
  have e := he x
  cases u : f x with
  | ofNat n => rw [code_pos]; rw [Int.ofNat_eq_natCast] at u; split <;> omega
  | negSucc n => rw [code_neg]; split <;> omega

theorem minus {f : α → ℤ} (hf : Primrec f) : Primrec fun x => -f x :=
  diff (neg.comp hf) (pos.comp hf) (by intro x; omega)

theorem plus {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun x => f x + g x :=
  diff (nat_add.comp (pos.comp hf) (pos.comp hg)) (nat_add.comp (neg.comp hf) (neg.comp hg))
    (by intro x; omega)

theorem sub {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun x => f x - g x :=
  (plus hf (minus hg)).of_eq fun _ => (sub_eq_add_neg _ _).symm

theorem scale (a : ℕ) {f : α → ℤ} (hf : Primrec f) :
    Primrec fun x => (a : ℤ) * f x := by
  induction a with
  | zero => simpa using (const (α := α) (0 : ℤ))
  | succ a ih => exact (plus ih hf).of_eq fun _ => by simp [add_mul]

/-- A fold from the last index to zero agrees with the head-first pack. -/
private theorem pack_aux (n : ℕ) (f : ℕ → ℕ) (m : ℕ) (hm : m ≤ n) :
    Nat.rec (motive := fun _ => ℕ) 0 (fun i z => Nat.pair (f (n-(i+1))) z) m =
      Coding.pack m (fun j => f (n-m+j)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.rec_add_one, ih (by omega), Coding.pack, Nat.add_zero]
    congr 2
    funext i
    congr 1
    omega

theorem pack_pr {n : α → ℕ} {f : α → ℕ → ℕ}
    (hn : Primrec n) (hf : Primrec₂ f) : Primrec fun x => Coding.pack (n x) (f x) := by
  have step : Primrec₂ fun x : α => fun p : ℕ × ℕ =>
      Nat.pair (f x (n x - (p.1 + 1))) p.2 :=
    Primrec₂.mk (Primrec₂.natPair.comp
      (hf.comp fst (nat_sub.comp (hn.comp fst) (succ.comp (fst.comp snd)))) (snd.comp snd))
  apply (nat_rec' hn (const 0) step).of_eq
  intro x
  simpa using pack_aux (n x) (f x) (n x) le_rfl

theorem vec_pr {d : α → ℕ} {f : α → ℕ → ℤ} {v : ∀ a, Vec (d a)}
    (hd : Primrec d) (hf : Primrec₂ f) (he : ∀ a i, f a (i : Fin (d a)).val = v a i) :
    Primrec fun a => vecCode (v a) := by
  let u := fun a j => if j < d a then Nat.pair (f a j).toNat (-(f a j)).toNat else 0
  have h : Primrec₂ u :=
    Primrec₂.mk (Primrec.ite (nat_lt.comp snd (hd.comp fst))
      (Primrec₂.natPair.comp (pos.comp (hf.comp fst snd)) (neg.comp (hf.comp fst snd))) (const _))
  apply (pack_pr hd h).of_eq
  intro a
  unfold vecCode
  congr 1
  funext j
  by_cases hj : j < d a
  · simp [u,hj,← he]
  · simp [u,hj]

theorem matrix_pr {d r : α → ℕ} {f : α → ℕ → ℕ → ℤ} {v : ∀ a, Fin (r a) → Vec (d a)}
    (hd : Primrec d) (hr : Primrec r) (hf : Primrec fun p : (α × ℕ) × ℕ => f p.1.1 p.1.2 p.2)
    (he : ∀ a i j, f a (i : Fin (r a)).val (j : Fin (d a)).val = v a i j) :
    Primrec fun a => matrixCode (v a) := by
  let u := fun a i => if i < r a then vecCode (fun j : Fin (d a) => f a i j.val) else 0
  have hv : Primrec fun p : α × ℕ => vecCode (fun j : Fin (d p.1) => f p.1 p.2 j.val) :=
    vec_pr (f := fun p j => f p.1 p.2 j) (hd.comp fst) (Primrec₂.mk hf) (by intros; rfl)
  have h : Primrec₂ u := Primrec₂.mk (Primrec.ite (nat_lt.comp snd (hr.comp fst)) hv (const _))
  apply (pack_pr hr h).of_eq
  intro a
  unfold matrixCode
  congr 1
  funext i
  by_cases hi : i < r a
  · simp [u,hi,← funext (he a ⟨i,hi⟩)]
  · simp [u,hi]

end RC3.SmallRows.PR
