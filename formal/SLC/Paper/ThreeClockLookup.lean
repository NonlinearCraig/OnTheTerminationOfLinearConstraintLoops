import SLC.Paper.ThreeClockTemplate
import SLC.Paper.ThreeClockCode

/-!
# Primitive recursive indexing of the variable-size three-clock graph

The static part of a vertex is looked up in a single fixed finite
table. The quotient of its number by the static table width stores
the remaining input length. Vertices outside the simulation image
still have legal offsets and in-range targets.
-/

namespace RC3.Template

open SLC.Machine

variable {L : Type} {w : ℕ}

private theorem switch {A B I : Type} [Primcodable A] [Primcodable B] [Fintype I]
    (f : A → I) (g : I → A → B) (d : B)
    (hf : ∀ i, PrimrecPred (fun x => f x = i)) (hg : ∀ i, Primrec (g i)) :
    Primrec fun x => g (f x) x := by
  classical
  have h (s : Finset I) : ∃ t : A → B, Primrec t ∧ ∀ x, f x ∈ s → t x = g (f x) x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_,Primrec.const d,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨t,ht,eq⟩ := ih
      refine ⟨_,Primrec.ite (hf i) (hg i) ht,?_⟩
      intro x hx
      by_cases hi : f x = i
      · simp [hi]
      · rw [if_neg hi,eq _ ((Finset.mem_insert.mp hx).resolve_left hi)]
  obtain ⟨_,ht,eq⟩ := h Finset.univ
  exact ht.of_eq (fun x => eq x (Finset.mem_univ _))

variable (σ : Node L 2 2 ≃ Fin w)

include σ in
theorem width_pos : 0 < w := Nat.zero_lt_of_lt (σ P).isLt

def number (u : Node L 2 2 × ℕ) : ℕ := (σ u.1).val + w*u.2

def which (i : ℕ) : Node L 2 2 := σ.symm ⟨i % w,Nat.mod_lt _ (width_pos σ)⟩

theorem which_number (u : Node L 2 2 × ℕ) : which σ (number σ u) = u.1 := by
  apply σ.injective
  apply Fin.ext
  simp [which,number,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (σ u.1).isLt]

theorem number_level (u : Node L 2 2 × ℕ) : number σ u / w = u.2 := by
  rw [number,Nat.add_mul_div_left _ _ (width_pos σ),Nat.div_eq_of_lt (σ u.1).isLt,zero_add]

theorem number_lt {u : Node L 2 2 × ℕ} {j : ℕ} (h : u.2 ≤ j) :
    number σ u < w*(j+1) := by
  have := Nat.mul_le_mul_left w h
  have := (σ u.1).isLt
  rw [number,Nat.mul_succ]
  omega

theorem resolve_le {pc : L} {a b k : ℕ} (h : k ≤ a+b) (u : Node L 2 2) :
    (resolve pc a b k u).2 ≤ a+b := by
  cases u with
  | inside => exact h
  | hub q =>
    cases q with
    | P | Q => exact Nat.zero_le _
    | main q =>
      cases q with
      | orig | clearFirst | clearSecond | stop => exact Nat.zero_le _
      | first i =>
        simp only [resolve,enterA,enterB]
        split_ifs <;> simp only <;> omega
      | second i =>
        simp only [resolve,enterB]
        split_ifs <;> simp only <;> omega

variable (M : L → Instr L) (pc : L)

def lookup (a b i : ℕ) (c : Bool) : ℕ × D :=
  let z := step M pc 2 2 (which σ i) c
  (number σ (resolve pc a b (i/w) z.1),z.2)

theorem lookup_inside (a b i : ℕ) (c : Bool) (h : i < w*(a+b+1)) :
    (lookup σ M pc a b i c).1 < w*(a+b+1) := by
  apply number_lt
  apply resolve_le
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (width_pos σ)).mpr
  rwa [Nat.mul_comm]

private theorem numeral_pr {A : Type} [Primcodable A] {f : A → ℕ}
    (v : Node L 2 2) (h : Primrec f) : Primrec fun x => number σ (v,f x) :=
  Primrec.nat_add.comp (Primrec.const (σ v).val) (Primrec.nat_mul.comp (Primrec.const w) h)

private theorem B_pr {A : Type} [Primcodable A] {j : A → ℕ} (h : Primrec j) :
    Primrec fun x => number σ (enterB pc (j x)) := by
  unfold enterB
  simp only [apply_ite (number σ)]
  exact Primrec.ite (Primrec.eq.comp h (Primrec.const _)) (Primrec.const _) (numeral_pr σ _ h)

private theorem A_pr {A : Type} [Primcodable A] {b j : A → ℕ}
    (hb : Primrec b) (h : Primrec j) :
    Primrec fun x => number σ (enterA pc (b x) (j x)) := by
  unfold enterA
  simp only [apply_ite (number σ)]
  exact Primrec.ite (Primrec.eq.comp h (Primrec.const _)) (B_pr σ pc hb) (numeral_pr σ _ h)

private theorem resolve_pr {A : Type} [Primcodable A] {a b k : A → ℕ}
    (ha : Primrec a) (hb : Primrec b) (hk : Primrec k) (u : Node L 2 2) :
    Primrec fun x => number σ (resolve pc (a x) (b x) (k x) u) := by
  cases u with
  | inside q c j => exact numeral_pr σ (.inside q c j) hk
  | hub q =>
    cases q with
    | P | Q => simp only [resolve]; exact Primrec.const _
    | main q =>
      cases q with
      | orig | clearFirst | clearSecond | stop => simp only [resolve]; exact Primrec.const _
      | first i =>
        apply A_pr σ pc hb
        by_cases h : i.val = 0
        · simp only [if_pos h]
          exact Primrec.nat_sub.comp hk (Primrec.const _)
        · simp only [if_neg h]
          exact ha
      | second i =>
        apply B_pr σ pc
        by_cases h : i.val = 0
        · simp only [if_pos h]
          exact Primrec.nat_sub.comp hk (Primrec.const _)
        · simp only [if_neg h]
          exact hb

theorem lookup_pr {a b : ℕ → ℕ} (ha : Primrec a) (hb : Primrec b) :
    Primrec fun z : ℕ × ℕ × Bool => lookup σ M pc (a z.1) (b z.1) z.2.1 z.2.2 := by
  let sel (z : ℕ × ℕ × Bool) := which σ z.2.1
  let g (u : Node L 2 2) (c : Bool) (z : ℕ × ℕ × Bool) :=
    let t := step M pc 2 2 u c
    (number σ (resolve pc (a z.1) (b z.1) (z.2.1/w) t.1),t.2)
  have fixed (u : Node L 2 2) (c : Bool) : Primrec (g u c) :=
    (resolve_pr σ pc (ha.comp Primrec.fst) (hb.comp Primrec.fst)
      (Primrec.nat_div.comp (Primrec.fst.comp Primrec.snd) (Primrec.const w))
      (step M pc 2 2 u c).1).pair (Primrec.const _)
  letI := Fintype.ofEquiv _ σ.symm
  apply switch sel (fun u z => g u z.2.2 z) (0,idle)
  · intro u
    apply (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.const w)) (Primrec.const (σ u).val)).of_eq
    intro z
    simp only [sel,which,Equiv.symm_apply_eq,Fin.ext_iff]
  · intro u
    apply (Primrec.cond (Primrec.snd.comp Primrec.snd) (fixed u true) (fixed u false)).of_eq
    rintro ⟨n,i,c⟩
    cases c <;> rfl

end RC3.Template
