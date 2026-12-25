import SLC.Theorem9
import SLC.Paper.Isolation
import Mathlib.Basic.Real.Basic

/-!
# Theorem 65. Controlling the next selector by one free bit

The four blocks of coordinates in the order used below are the signed
label, the independent bit, the edge selectors and the numerical state.
The parameter occurs only at the coefficient of the signed source label.
-/

namespace SLC.Bit

open Grid Selectors Finset
noncomputable section

variable {m d v k n : ℕ}

abbrev W (n : ℕ) := Fin n → ℝ
abbrev size (m d : ℕ) := m+d+2

def cast (x : Vec n) : W n := fun j => x j

def eta : Fin (size m d) := Fin.succ 0

def si (i : Fin m) : Fin (size m d) := (Fin.castAdd d i).succ.succ

def yi (j : Fin d) : Fin (size m d) := (Fin.natAdd m j).succ.succ

def sel {K : Type} (x : Fin (size m d) → K) (i : Fin m) : K := x (si i)
def pos {K : Type} (x : Fin (size m d) → K) (j : Fin d) : K := x (yi j)

def pack {K : Type} (s : Fin m → K) (z : Fin d → K) (w e : K) : Fin (size m d) → K :=
  Fin.cons w (Fin.cons e (Fin.append s z))

@[simp] theorem unpack {K : Type} (x : Fin (size m d) → K) :
    pack (sel x) (pos x) (x 0) (x eta) = x := by
  funext j
  cases j using Fin.cases with
  | zero => simp [pack]
  | succ i =>
    cases i using Fin.cases with
    | zero => simp [pack,eta]
    | succ t =>
      cases t using Fin.addCases <;> simp [pack,sel,pos,si,yi]

theorem eq_of_coord {K : Type} {x y : Fin (size m d) → K}
    (w : x 0 = y 0) (e : x eta = y eta) (s : sel x = sel y) (z : pos x = pos y) :
    x = y := by
  calc
    x = pack (sel x) (pos x) (x 0) (x eta) := (unpack x).symm
    _ = _ := by rw [w,e,s,z,unpack]

def old (x : Vec (size m d)) : Grid.State m d := ((sel x,pos x),x 0)

def tag (x : Grid.State m d) (e : ℤ) : Vec (size m d) := pack x.1.1 x.1.2 x.2 e

@[simp] theorem old_tag (x : Grid.State m d) (e : ℤ) : old (tag x e) = x := by
  refine Prod.ext (Prod.ext (funext fun j => ?_) (funext fun j => ?_)) ?_ <;>
    simp [old,tag,pack,sel,pos,si,yi]

@[simp] theorem eta_tag (x : Grid.State m d) (e : ℤ) : tag x e eta = e := by
  simp [tag,eta,pack]

/-- Only coinitial edges need distinct labels. -/
def Correct (G : Graph v m d k) (l : Fin m → Bool) : Prop :=
  ∀ i j, G.src i = G.src j → l i = l j → i = j

theorem color {G : Graph v m d k} (hb : G.Binary) : ∃ l, Correct G l := by
  classical
  let least (i : Fin m) := ∀ j, G.src i = G.src j → i ≤ j
  have small (i j : Fin m) (he : G.src i = G.src j) (lt : i < j) :
      least i ∧ ¬ least j := by
    refine ⟨fun u h => ?_,fun f => lt.not_ge (f i he.symm)⟩
    rcases hb i j u he h with h|h|h
    · exact False.elim (lt.ne h)
    · exact h.le
    · exact lt.le.trans h.le
  refine ⟨fun i => decide (least i),fun i j h eq => ?_⟩
  rcases lt_trichotomy i j with lt|e|gt
  · obtain ⟨a,b⟩ := small i j h lt
    simp [a,b] at eq
  · exact e
  · obtain ⟨a,b⟩ := small j i h.symm gt
    simp [a,b] at eq

variable (S : System v m d k) (l : Fin m → Bool)

def mass (f : Fin m → Fin v) (s : W m) (u : Fin v) : ℝ :=
  ∑ j, if f j = u then s j else 0

def Side (x : W (size m d)) : Prop :=
  (∀ j, 0 ≤ sel x j) ∧ (∑ j, sel x j) = 1 ∧
  (∀ i, (S.G.b i : ℝ) ≤ ∑ j, (S.G.A i j : ℝ) * pos x j) ∧
  x 0 = ∑ j, (S.sign j : ℝ) * sel x j

def Feed (x y : W (size m d)) : Prop :=
  (∀ i, pos y i = (∑ j, (S.G.L i j : ℝ) * pos x j) +
    ∑ j, (S.G.offset j i : ℝ) * sel x j) ∧
  ∀ u, mass S.G.dst (sel x) u = mass S.G.src (sel y) u

def Gates (x y : W (size m d)) : Prop :=
  ∀ j, if l j then sel y j ≤ x eta else sel y j + x eta ≤ 1

def Body (x y : W (size m d)) : Prop :=
  Side S x ∧ Side S y ∧ Feed S x y ∧ 0 ≤ x eta ∧ x eta ≤ 1 ∧ Gates l x y

def Edge (p : ℕ) (x y : W (size m d)) : Prop :=
  pos x S.c - pos x S.a ≤ (p : ℝ) * x 0 ∧ 0 ≤ y eta ∧ y eta ≤ 1 ∧ Body S l x y

theorem side_cast (x : Vec (size m d)) :
    Side S (cast x) ↔ S.RowsAt 1 (old x).1 ∧ x 0 = S.label (sel x) := by
  simp only [Side,Grid.System.RowsAt,old,Grid.System.label,Nat.cast_one,one_mul]
  have h : (∑ j, sel x j * S.sign j) = ∑ j, S.sign j * sel x j := by
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [h]
  simp only [sel,pos,cast]
  norm_cast
  simp only [and_assoc]

theorem feed_cast (x y : Vec (size m d)) :
    Feed S (cast x) (cast y) ↔
      (∀ i, pos y i = (∑ j, S.G.L i j * pos x j) +
        ∑ j, sel x j * S.G.offset j i) ∧
      ∀ u, flow S.G.dst (sel x) u = flow S.G.src (sel y) u := by
  have h (i : Fin d) : (∑ j, sel x j * S.G.offset j i) = ∑ j, S.G.offset j i * sel x j :=
    sum_congr rfl fun _ _ => mul_comm _ _
  have mcast (f : Fin m → Fin v) (z : Vec (size m d)) (u : Fin v) :
      mass f (sel (cast z)) u = (flow f (sel z) u : ℝ) := by
    simp [mass,flow,sel,cast,apply_ite Int.cast]
  simp only [Feed,h,mcast,Int.cast_inj]
  simp only [sel,pos,cast]
  norm_cast

theorem edge_cast (p : ℕ) (x y : Vec (size m d)) :
    Edge S l p (cast x) (cast y) ↔
      (S.withCode p).Step 1 (old x) (old y) ∧ 0 ≤ x eta ∧ x eta ≤ 1 ∧
        0 ≤ y eta ∧ y eta ≤ 1 ∧ Gates l (cast x) (cast y) := by
  simp only [Edge,Body,side_cast,feed_cast]
  have proj : pos (cast x) S.c - pos (cast x) S.a ≤ (p : ℝ) * cast x 0 ↔
      pos x S.c - pos x S.a ≤ (p : ℤ)*x 0 := by simp only [pos,cast]; norm_cast
  have lo (a : Vec (size m d)) : 0 ≤ cast a eta ↔ 0 ≤ a eta := by unfold cast; norm_cast
  have hi (a : Vec (size m d)) : cast a eta ≤ 1 ↔ a eta ≤ 1 := by unfold cast; norm_cast
  rw [proj,lo,lo,hi,hi]
  change _ ↔ (S.RowsAt 1 (old x).1 ∧ S.RowsAt 1 (old y).1 ∧
    (∀ i, pos y i = (∑ j, S.G.L i j * pos x j) +
      ∑ j, sel x j * S.G.offset j i) ∧
    (∀ u, flow S.G.dst (sel x) u = flow S.G.src (sel y) u) ∧
    x 0 = S.label (sel x) ∧ y 0 = S.label (sel y) ∧
    pos x S.c - pos x S.a ≤ (p : ℤ)*x 0) ∧ _
  tauto

/-- Projection forgets the bit. A run is lifted using its next selector. -/
theorem nt_iff (p : ℕ) :
    Nontermination (fun x y => Edge S l p (cast x) (cast y)) ↔
      Nontermination ((S.withCode p).Step 1) := by
  constructor
  · rintro ⟨_,x,_,run⟩
    exact ⟨_,fun t => old (x t),rfl,fun t => ((edge_cast S l p _ _).mp (run t)).1⟩
  · rintro ⟨_,x,_,run⟩
    have hot_next (t : ℕ) : ∃ j, (x (t+1)).1.1 = hot j := by
      obtain ⟨_,_,_,e,_⟩ := (Graph.encoded_iff _ _ _).mp
        ((System.integer_step _ _ _).mp (run t)).1
      exact ⟨_,e⟩
    choose j hj using hot_next
    let b (t : ℕ) : ℤ := if l (j t) then 1 else 0
    have ok (t : ℕ) : 0 ≤ b t ∧ b t ≤ 1 := by unfold b; split <;> simp
    refine ⟨_,fun t => tag (x t) (b t),rfl,fun t => (edge_cast S l p _ _).mpr ?_⟩
    simp only [old_tag,eta_tag]
    refine ⟨run t,(ok t).1,(ok t).2,(ok _).1,(ok _).2,fun i => ?_⟩
    have eq : sel (cast (tag (x (t+1)) (b (t+1)))) i = (hot (j t) i : ℝ) := by
      change ((old (tag (x (t+1)) (b (t+1)))).1.1 i : ℝ) = _
      rw [old_tag,hj]
    rw [eq]
    change if l i then _ ≤ (tag (x t) (b t) eta : ℝ)
      else _ + (tag (x t) (b t) eta : ℝ) ≤ _
    rw [eta_tag]
    by_cases hi : i = j t
    · subst i
      cases h : l (j t) <;> simp [b,h,hot]
    · cases h : l (j t) <;> cases l i <;> simp [b,h,hot,hi]

end
end SLC.Bit
