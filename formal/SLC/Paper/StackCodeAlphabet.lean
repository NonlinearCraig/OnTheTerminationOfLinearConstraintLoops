import SLC.Paper.StackCodeTape
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
# Digit assignment for a finite control and alphabet

Give each unmarked or marked symbol a serial number in the first block of
N positive digits. Shift the marked outputs by N and keep zero for padding.
The unoccupied digits may be decoded arbitrarily.
-/

namespace SLC.StackCode

theorem exists_codec {α σ : Type} [Fintype α] [Fintype σ] [Nonempty σ]
    (blank : α) (out : σ → Prop) :
    ∃ (m k : ℕ) (e : Codec m α σ), e.blank = blank ∧ 1 ≤ k ∧ k ≤ m ∧
      ∀ q a, out q ↔ k ≤ (e.mark q a).val := by
  classical
  let Item := Option σ × α
  let n := Fintype.card Item
  let num : Item ≃ Fin n := Fintype.equivFin Item
  have pos : 0 < n := Nat.zero_lt_of_lt (num (none,blank)).isLt
  let encode (x : Item) (h : Prop) : Digit (n+n) :=
    ⟨(num x).val + 1 + (if h then n else 0), by
      have l := (num x).isLt
      split <;> omega⟩
  let serial (i : Digit (n+n)) : Fin n :=
    ⟨if i.val ≤ n then i.val-1 else i.val-(n+1), by
      have l := i.isLt
      split <;> omega⟩
  let decode (i : Digit (n+n)) : Item :=
    if i.val = 0 then (none,blank) else num.symm (serial i)
  have recover (x : Item) (h : Prop) : decode (encode x h) = x := by
    have l := (num x).isLt
    have eq : serial (encode x h) = num x := by
      apply Fin.ext
      simp only [serial,encode]
      split_ifs <;> omega
    have nz : (encode x h).val ≠ 0 := by
      simp only [encode]
      omega
    rw [show decode (encode x h) = num.symm (serial (encode x h)) from if_neg nz,
      eq,Equiv.symm_apply_apply]
  let e : Codec (n+n) α σ := {
    blank := blank
    plain := fun a => encode (none,a) False
    mark := fun q a => encode (some q,a) (out q)
    read := fun i => (decode i).2
    control := fun i => (decode i).1.getD (Classical.choice inferInstance)
    empty := by simp [decode]
    plain_ok := by intro a; rw [recover]
    mark_ok := by intro q a; rw [recover]
    control_ok := by intro q a; rw [recover]; rfl
  }
  refine ⟨n+n,n+1,e,rfl,by omega,by omega,?_⟩
  intro q a
  have lt := (num (some q,a)).isLt
  change out q ↔ n+1 ≤ (num (some q,a)).val + 1 + (if out q then n else 0)
  by_cases h : out q
  · rw [if_pos h]
    exact iff_of_true h (by omega)
  · rw [if_neg h]
    exact iff_of_false h (by omega)

end SLC.StackCode
