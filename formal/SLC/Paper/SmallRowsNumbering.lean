import SLC.Paper.SmallRows
import SLC.Paper.ThreeClockCode
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Enumerating the row and column types uniformly

The enumeration depends on the vertex count. On valid indices its
primitive recursive lookup returns the row or column name with the
vertex bounds erased.
-/

namespace RC3.SmallRows
open Primrec

noncomputable instance : Primcodable Axis := Primcodable.ofEquiv _ (Fintype.equivFin Axis)

structure Numbering {T : ℕ → Type} {U : Type} [Primcodable U]
    (erase : ∀ n, T n → U) where
  size : ℕ → ℕ
  enum : ∀ n, T n ≃ Fin (size n)
  get : ℕ → ℕ → U
  size_pr : Primrec size
  get_pr : Primrec₂ get
  lookup : ∀ n i, get n (i : Fin (size n)).val = erase n ((enum n).symm i)

namespace Numbering

variable {T S : ℕ → Type} {U W : Type} [Primcodable U] [Primcodable W]
    {f : ∀ n, T n → U} {g : ∀ n, S n → W}

def sum (e : Numbering f) (d : Numbering g) :
    Numbering (fun n => Sum.map (f n) (g n)) where
  size n := e.size n + d.size n
  enum n := (Equiv.sumCongr (e.enum n) (d.enum n)).trans finSumFinEquiv
  get n j := if j < e.size n then .inl (e.get n j) else .inr (d.get n (j - e.size n))
  size_pr := nat_add.comp e.size_pr d.size_pr
  get_pr := Primrec₂.mk (Primrec.ite (nat_lt.comp snd (e.size_pr.comp fst))
    (sumInl.comp (e.get_pr.comp fst snd))
    (sumInr.comp (d.get_pr.comp fst (nat_sub.comp snd (e.size_pr.comp fst)))))
  lookup n i := by
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
    cases j with
    | inl j =>
      rw [Equiv.symm_trans_apply,Equiv.symm_apply_apply]
      simp [j.isLt,e.lookup]
    | inr j =>
      rw [Equiv.symm_trans_apply,Equiv.symm_apply_apply]
      simp [d.lookup]

def prod (e : Numbering f) (d : Numbering g) :
    Numbering (fun n => Prod.map (f n) (g n)) where
  size n := e.size n * d.size n
  enum n := (Equiv.prodCongr (e.enum n) (d.enum n)).trans finProdFinEquiv
  get n j := (e.get n (j / d.size n),d.get n (j % d.size n))
  size_pr := nat_mul.comp e.size_pr d.size_pr
  get_pr := Primrec₂.mk ((e.get_pr.comp fst (nat_div.comp snd (d.size_pr.comp fst))).pair
    (d.get_pr.comp fst (nat_mod.comp snd (d.size_pr.comp fst))))
  lookup n i := Prod.ext (e.lookup n i.divNat) (d.lookup n i.modNat)

def vertices : Numbering (fun n => @Fin.val n) where
  size := id
  enum _ := Equiv.refl _
  get _ j := j
  size_pr := .id
  get_pr := .right
  lookup _ _ := rfl

noncomputable def fixed (u : U) [Fintype U] :
    Numbering (T := fun _ => U) (fun _ => id) where
  size _ := Fintype.card U
  enum _ := Fintype.equivFin U
  get _ j := (Fintype.equivFin U).symm ⟨j % Fintype.card U,
    Nat.mod_lt _ (Fintype.card_pos_iff.mpr ⟨u⟩)⟩
  size_pr := .const _
  get_pr := Primrec₂.mk ((dom_finite (Fintype.equivFin U).symm).comp
    (fin_val_iff.mp (nat_mod.comp snd (const _))))
  lookup _ j := by simp [Nat.mod_eq_of_lt j.isLt]

end Numbering

def eraseE (n : ℕ) : Pick (Fin n) → Pick ℕ := Prod.map Fin.val id
def eraseC (n : ℕ) : Col (Fin n) → Col ℕ := Sum.map (eraseE n) (Sum.map id id)
def eraseQ (n : ℕ) : Equation (Fin n) → Equation ℕ :=
  Sum.map id (Sum.map Fin.val (Sum.map id id))
def eraseI (n : ℕ) : Index (Fin n) → Index ℕ :=
  Sum.map (Prod.map id (eraseC n)) (Prod.map id (eraseQ n))

open Numbering

noncomputable def columns : Numbering eraseC :=
  (vertices.prod (fixed false)).sum ((fixed Axis.x0).sum (fixed false))

noncomputable def equations : Numbering eraseQ :=
  (fixed false).sum (vertices.sum ((fixed Axis.x0).sum (fixed false)))

noncomputable def indices : Numbering eraseI :=
  ((fixed false).prod columns).sum ((fixed false).prod equations)

variable {n : ℕ}

theorem eraseE_inj : Function.Injective (eraseE n) := by
  rintro ⟨v,b⟩ ⟨w,c⟩ h
  simp [eraseE,Fin.val_inj] at h
  exact Prod.ext h.1 h.2

theorem eraseC_inj : Function.Injective (eraseC n) := by
  rintro (v|v) (w|w) h <;> simp [eraseC] at h ⊢
  · exact eraseE_inj h
  · exact h

@[simp] theorem unit_erase (i j : Col (Fin n)) :
    unit (eraseC n i) (eraseC n j) = unit i j := by
  simp [unit,eraseC_inj.eq_iff]

@[simp] theorem guard_erase (i j : Col (Fin n)) :
    guard (eraseC n i) (eraseC n j) = guard i j := by
  rcases i with e|a|b
  · exact unit_erase _ _
  · change (if guarded a then unit (eraseC n (.inr (.inl a))) else 0) (eraseC n j) =
      (if guarded a then unit (.inr (.inl a)) else 0) j
    split <;> simp
  · exact unit_erase (.inr (.inr b)) j

@[simp] theorem data_erase (a : Axis) (j : Col (Fin n)) :
    data a (eraseC n j) = data a j := unit_erase (.inr (.inl a)) _

@[simp] theorem shear_erase (a : Axis) (j : Col (Fin n)) :
    rowShear a (eraseC n j) = rowShear a j := by cases a <;> simp [rowShear]

@[simp] theorem mass_erase (j : Col (Fin n)) :
    sumMass (eraseC n j) = sumMass j := by simp [sumMass]

@[simp] theorem money_erase (b : Bool) (j : Col (Fin n)) :
    money b (eraseC n j) = money b j := unit_erase (.inr (.inr b)) _

@[simp] theorem count_erase (j : Col (Fin n)) : count (eraseC n j) = count j := by
  cases j <;> rfl

variable (f : Family) (k : ℕ)

@[simp] theorem label_erase (a : Axis) (j : Col (Fin (f.v k))) :
    label (f.s k) a (eraseC (f.v k) j) = label (f.step k) a j := by
  cases j <;> rfl

@[simp] theorem src_erase (u : Fin n) (j : Col (Fin n)) :
    flow Prod.fst u.val (eraseC n j) = flow Prod.fst u j := by
  cases j <;> simp [flow,eraseC,eraseE,select,Fin.val_inj]

@[simp] theorem dst_erase (u : Fin (f.v k)) (j : Col (Fin (f.v k))) :
    flow (target (f.s k)) u.val (eraseC (f.v k) j) = flow (target (f.step k)) u j := by
  cases j <;> simp [flow,eraseC,eraseE,select,target,Family.step,Fin.ext_iff]

@[simp] theorem mark_erase (b : Bool) (j : Col (Fin (f.v k))) :
    unit (.inl (mark (f.p k) (f.q k) b,false)) (eraseC (f.v k) j) =
      unit (.inl (mark (f.P k) (f.Q k) b,false)) j := by
  cases b
  · exact unit_erase (.inl (f.P k,false)) j
  · exact unit_erase (.inl (f.Q k,false)) j

@[simp] theorem left_erase (i : Equation (Fin (f.v k))) (j : Col (Fin (f.v k))) :
    left (f.s k) (f.p k) (f.q k) (eraseQ (f.v k) i) (eraseC (f.v k) j) =
      left (f.step k) (f.P k) (f.Q k) i j := by
  rcases i with (_|_)|v|a|b <;> simp [left,eraseQ]

@[simp] theorem right_erase (i : Equation (Fin n)) (j : Col (Fin n)) :
    right (eraseQ n i) (eraseC n j) = right i j := by
  rcases i with (_|_)|v|a|b <;> simp [right,eraseQ]

theorem A_erase (i : Index (Fin (f.v k))) (j : Col (Fin (f.v k))) :
    A (f.s k) (f.p k) (f.q k) (eraseI (f.v k) i) (eraseC (f.v k) j) =
      A (f.step k) (f.P k) (f.Q k) i j := by
  rcases i with ⟨_|_,c⟩|⟨_|_,q⟩ <;> simp [eraseI,A,sign]

theorem B_erase (i : Index (Fin n)) (j : Col (Fin n)) :
    B (eraseI n i) (eraseC n j) = B i j := by
  rcases i with ⟨_|_,c⟩|⟨_|_,q⟩ <;> simp [eraseI,B,sign]

theorem rhs_erase (i : Index (Fin n)) : rhs (eraseI n i) = rhs i := by
  rcases i with ⟨_,c⟩|⟨_,e|v|a|b⟩ <;> rfl

end RC3.SmallRows
