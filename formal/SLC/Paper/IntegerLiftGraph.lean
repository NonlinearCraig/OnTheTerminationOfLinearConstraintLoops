import SLC.Paper.IntegerLiftPencils
import SLC.Budgets

/-!
# The finite graph of residue vectors and output windows

A vertex remembers n+1 letters. A successor contributes the last letter
needed by the degree n+1 identities. A path with as many edges as vertices
supplies a positive cycle, which lifts to integer paths of all lengths.
-/

namespace SLC.IntegerLift
open Polynomial Finset Budgets

section Pump

variable {V : Type} [Fintype V] {R : V → V → Prop}

/-- Finite exhaustive decision, on any finite type with decidable edges. -/
def graphCheck (R : V → V → Prop) [DecidableRel R] : Bool :=
  decide (∃ z : Fin (Fintype.card V + 1) → V,
    ∀ t : Fin (Fintype.card V), R (z t.castSucc) (z t.succ))

theorem pump {k : ℕ} (z : ℕ → V) (h : ∀ t < k, R (z t) (z (t+1)))
    (hk : Fintype.card V ≤ k) : Cycle R := by
  have bad : ¬ Function.Injective (fun i : Fin (k+1) => z i.val) := by
    intro i
    have a := Fintype.card_le_of_injective _ i
    rw [Fintype.card_fin] at a
    omega
  rw [Function.Injective] at bad
  push Not at bad
  obtain ⟨i,j,e,ne⟩ := bad
  have aux (a b : ℕ) (ha : a < b) (hb : b ≤ k) (eq : z a = z b) : Cycle R := by
    have path (u v : ℕ) (le : u ≤ v) (up : v ≤ k) : Walk R (z u) (z v) := by
      induction v, le using Nat.le_induction with
      | base => exact .nil _
      | succ v le ih =>
        have add {x y w : V} (p : Walk R x y) (g : R y w) : Walk R x w := by
          induction p with
          | nil => exact .cons g (.nil _)
          | cons f _ ih => exact .cons f (ih g)
        exact add (ih (by omega)) (h v up)
    exact ⟨z a,z (a+1),h a (by omega),eq.symm ▸ path (a+1) b ha hb⟩
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact aux i.val j.val lt (by omega) e
  · exact aux j.val i.val lt (by omega) e.symm

theorem graphCheck_iff [DecidableRel R] : graphCheck R = true ↔ Cycle R := by
  rw [graphCheck,decide_eq_true_eq]
  constructor
  · rintro ⟨z,hz⟩
    let x := fun t => if h : t < Fintype.card V + 1 then z ⟨t,h⟩ else z 0
    refine pump x (fun i hi => ?_) le_rfl
    simp only [x,dif_pos (show i < Fintype.card V+1 by omega),
      dif_pos (show i+1 < Fintype.card V+1 by omega)]
    exact hz ⟨i,hi⟩
  · intro c
    obtain ⟨x,hx⟩ := c.infinite
    exact ⟨fun i => x i.val,fun i => hx i.val⟩

end Pump

variable {n s m : ℕ} {α : Type}

abbrev Vertex (n m : ℕ) (α : Type) :=
  (Fin n → ZMod m) × (Fin (n+1) → α)

theorem vertices [NeZero m] [Fintype α] :
    Fintype.card (Vertex n m α) = m^n * (Fintype.card α)^(n+1) := by
  simp [Vertex,ZMod.card]

variable (A B : Matrix (Fin s) (Fin n) ℤ) (L : Matrix (Fin s) (Fin s) ℚ[X])
    (read : α → Fin s → ℤ)

def segment (u v : Vertex n m α) (d : ℕ) : α :=
  if h : d < n+1 then u.2 ⟨d,h⟩ else v.2 (Fin.last n)

def label (a : ℕ → α) : Word (Fin s) ℤ := fun i t => read (a t) i

def testWindow (u v : Vertex n m α) : Prop :=
  ∀ i, ∑ j, ∑ d ∈ (L i j).support,
    (L i j).coeff d * (read (segment u v d) j : ℚ) = 0

def arc (u v : Vertex n m α) : Prop :=
  step (A.map (Int.castRingHom (ZMod m))) (B.map (Int.castRingHom (ZMod m))) u.1 v.1 =
    (fun i => (read (u.2 0) i : ZMod m)) ∧
  (∀ j : Fin n, v.2 j.castSucc = u.2 j.succ) ∧ testWindow L read u v

instance arc_dec [DecidableEq α] : DecidableRel (arc (m := m) A B L read) :=
  fun _ _ => by unfold arc testWindow; infer_instance

theorem window_iff (hd : ∀ i j, (L i j).natDegree ≤ n+1) (a : ℕ → α)
    (u v : Vertex n m α) (t : ℕ) (e : ∀ d ≤ n+1, segment u v d = a (t+d)) :
    testWindow L read u v ↔ ∀ i, run L (castWord rat (label read a)) i t = 0 := by
  have eq (i : Fin s) :
      (∑ j, ∑ d ∈ (L i j).support, (L i j).coeff d * (read (segment u v d) j : ℚ)) =
      run L (castWord rat (label read a)) i t := by
    rw [run_apply]
    apply sum_congr rfl
    intro j _
    rw [act_sum]
    apply sum_congr rfl
    intro d hd'
    rw [e d ((le_natDegree_of_mem_supp d hd').trans (hd i j))]
    rfl
  simp only [testWindow,eq]

def encodeVertex (m : ℕ) (x : ℕ → Fin n → ℤ) (a : ℕ → α) (t : ℕ) : Vertex n m α :=
  (fun j => (x t j : ZMod m),fun d => a (t+d.val))

theorem arcs_of_finite (hd : ∀ i j, (L i j).natDegree ≤ n+1)
    (ann : L * rational (pencil A B) = 0) (m : ℕ)
    (x : ℕ → Fin n → ℤ) (a : ℕ → α) (k : ℕ)
    (hx : ∀ t < k+(n+1), step A B (x t) (x (t+1)) = read (a t)) :
    ∀ t < k, arc A B L read (encodeVertex m x a t) (encodeVertex m x a (t+1)) := by
  have runx : FiniteRun A B (label read a) (k+(n+1)) (fun t => x t.val) :=
    fun t => hx t.val t.isLt
  intro t ht
  refine ⟨finite_reduce runx m ⟨t,by omega⟩,fun j => ?_,?_⟩
  · change a (t+1+j.val) = a (t+(j.val+1))
    congr 1
    omega
  · apply (window_iff L read hd a _ _ t ?_).mpr
    · intro i
      apply finite_identity runx L ann
      intro j d h
      have := (le_natDegree_of_mem_supp d h).trans (hd i j)
      omega
    · intro d he
      unfold segment
      split
      · rfl
      · change a (t+1+n) = a (t+d)
        congr 1
        omega

theorem word_of_arcs (hd : ∀ i j, (L i j).natDegree ≤ n+1)
    (z : ℕ → Vertex n m α) (hz : ∀ t, arc A B L read (z t) (z (t+1))) :
    let a := fun t => (z t).2 0
    run L (castWord rat (label read a)) = 0 ∧
      ResidueWord A B (label read a) m (fun t => (z t).1) := by
  let a := fun t => (z t).2 0
  have pos (t d : ℕ) (h : d < n+1) : (z t).2 ⟨d,h⟩ = a (t+d) := by
    induction d generalizing t with
    | zero => rfl
    | succ d ih =>
      have e := (hz t).2.1 ⟨d,by omega⟩
      exact e.symm.trans ((ih (t+1) (by omega)).trans (by congr 1; omega))
  refine ⟨?_,fun t => (hz t).1⟩
  funext i t
  have g : ∀ d ≤ n+1, segment (z t) (z (t+1)) d = a (t+d) := by
    intro d he
    unfold segment
    split
    · exact pos _ _ _
    · exact (pos (t+1) n (by omega)).trans (by congr 1; omega)
  exact (window_iff L read hd a _ _ t g).mp (hz t).2.2 i

structure Correct (m : ℕ) : Prop where
  pos : 0 < m
  deg : ∀ i j, (L i j).natDegree ≤ n+1
  ann : L * rational (pencil A B) = 0
  lift : ∀ b : Word (Fin s) ℤ, run L (castWord rat b) = 0 →
    (∃ r, ResidueWord A B b m r) → ∀ ℓ, ∃ x, FiniteRun A B b ℓ x

theorem correct_exists : ∃ m L, Correct A B L m := by
  obtain ⟨m,W,pos,ann,deg,iff⟩ := one_modulus A B
  exact ⟨m,W,pos,deg,ann,fun b e h => (iff b).mpr ⟨e,h⟩⟩

def Over (k : ℕ) : Prop :=
  ∃ (x : ℕ → Fin n → ℤ) (a : ℕ → α), ∀ t < k, step A B (x t) (x (t+1)) = read (a t)

theorem path_cycle [Fintype α] (spec : Correct A B L m) {k : ℕ}
    (size : m^n * (Fintype.card α)^(n+1) ≤ k)
    (h : Over A B read (k+(n+1))) : Cycle (arc (m := m) A B L read) := by
  haveI : NeZero m := ⟨spec.pos.ne'⟩
  obtain ⟨x,a,hx⟩ := h
  exact pump _ (arcs_of_finite A B L read spec.deg spec.ann m x a k hx)
    (by rwa [vertices])

theorem cycle_paths (spec : Correct A B L m) (h : Cycle (arc (m := m) A B L read)) :
    ∀ k, Over A B read k := by
  obtain ⟨z,hz⟩ := h.infinite
  let a := fun t => (z t).2 0
  obtain ⟨p,w⟩ := word_of_arcs A B L read spec.deg z hz
  intro k
  obtain ⟨x,hx⟩ := spec.lift (label read a) p ⟨_,w⟩ k
  let y := fun t => if h : t < k+1 then x ⟨t,h⟩ else 0
  refine ⟨y,a,fun t ht => ?_⟩
  simp only [y,dif_pos (show t < k+1 by omega),dif_pos (show t+1 < k+1 by omega)]
  exact hx ⟨t,ht⟩

theorem check_over [NeZero m] [Fintype α] [DecidableEq α] (spec : Correct A B L m) :
    graphCheck (arc (m := m) A B L read) = true ↔ ∀ k, Over A B read k := by
  rw [graphCheck_iff]
  exact ⟨cycle_paths A B L read spec,fun h => path_cycle A B L read spec le_rfl (h _)⟩

end SLC.IntegerLift
