import SLC.Selectors
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Compiling the selector equations into integer inequalities

Flatten a selector and its numerical vector in that order. Each equality
contributes two weak inequalities. The resulting `Rows` is the same
type used for fixed-start compactness.
-/

namespace SLC.Selectors

open Finset
open SLC.Budgets (Walk Cycle)

variable {m v d k n r s : ℕ}

def pack (p : Point m d) : Vec (m+d) := Fin.append p.1 p.2

def unpack (x : Vec (m+d)) : Point m d :=
  (fun i => x (i.castAdd d), fun j => x (Fin.natAdd m j))

@[simp] theorem unpack_pack (p : Point m d) : unpack (pack p) = p := by
  apply Prod.ext <;> funext i <;> simp [unpack, pack]

@[simp] theorem pack_unpack (x : Vec (m+d)) : pack (unpack x) = x := by
  funext i
  cases i using Fin.addCases <;> simp [pack, unpack]

private def stack (P : Rows n r) (Q : Rows n s) : Rows n (r+s) where
  lhs := Fin.append P.lhs Q.lhs
  rhs := Fin.append P.rhs Q.rhs

private theorem stack_iff (P : Rows n r) (Q : Rows n s) (x y : Vec n) :
    (stack P Q).Step x y ↔ P.Step x y ∧ Q.Step x y := by
  unfold Rows.Step
  rw [Fin.forall_fin_add]
  simp only [stack, Fin.append_left, Fin.append_right]

private def tight (P : Rows n r) : Rows n (r+r) :=
  stack P ⟨fun i => -P.lhs i, fun i => -P.rhs i⟩

private theorem tight_iff (P : Rows n r) (x y : Vec n) :
    (tight P).Step x y ↔ ∀ i, P.lhs i (x,y) = P.rhs i := by
  rw [tight, stack_iff]
  simp only [Rows.Step, AddMonoidHom.neg_apply, neg_le_neg_iff]
  exact ⟨fun ⟨h, k⟩ i => le_antisymm (k i) (h i),
         fun h => ⟨fun i => (h i).ge, fun i => (h i).le⟩⟩

private def swapRows (P : Rows n r) : Rows n r where
  lhs i := (P.lhs i).comp (AddMonoidHom.mk' Prod.swap Prod.swap_add)
  rhs := P.rhs

private theorem swapRows_iff (P : Rows n r) (x y : Vec n) :
    (swapRows P).Step x y ↔ P.Step y x := Iff.rfl

private def entries (m d : ℕ) : Rows (m+d) m where
  lhs i := AddMonoidHom.mk' (fun p => (unpack p.1).1 i) (fun _ _ => rfl)
  rhs _ := 0

private def mass (m d : ℕ) : Rows (m+d) 1 where
  lhs _ := AddMonoidHom.mk' (fun p => ∑ i, (unpack p.1).1 i)
    (by intro p q; simp [unpack, sum_add_distrib])
  rhs _ := 1

private theorem flow_add (f : Fin m → Fin v) (a b : Vec m) (u : Fin v) :
    flow f (a+b) u = flow f a u + flow f b u := by
  unfold flow
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases eq : f i = u <;> simp [eq]

namespace Graph

variable (G : Graph v m d k)

private def guardRows : Rows (m+d) k where
  lhs r := AddMonoidHom.mk' (fun p => ∑ j, G.A r j * (unpack p.1).2 j)
    (by intro p q; simp [unpack, mul_add, sum_add_distrib])
  rhs := G.b

private def stateRows : Rows (m+d) (m+2+k) :=
  stack (stack (entries m d) (tight (mass m d))) G.guardRows

private theorem stateRows_iff (x y : Vec (m+d)) :
    G.stateRows.Step x y ↔ Valid (unpack x).1 ∧ G.Guard (unpack x).2 := by
  rw [stateRows, stack_iff, stack_iff, tight_iff, Fin.forall_fin_one]
  rfl

private def updateRows : Rows (m+d) d where
  lhs i := AddMonoidHom.mk' (fun p =>
      (unpack p.2).2 i - ((∑ j, G.L i j * (unpack p.1).2 j) +
        ∑ e, (unpack p.1).1 e * G.offset e i))
    (by
      intro p q
      simp only [unpack, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        mul_add, add_mul, sum_add_distrib]
      omega)
  rhs _ := 0

private def linkRows : Rows (m+d) v where
  lhs u := AddMonoidHom.mk' (fun p =>
      flow G.dst (unpack p.1).1 u - flow G.src (unpack p.2).1 u)
    (by
      intro p q
      change flow G.dst ((unpack p.1).1 + (unpack q.1).1) u -
        flow G.src ((unpack p.2).1 + (unpack q.2).1) u = _
      rw [flow_add, flow_add]
      dsimp only
      omega)
  rhs _ := 0

/-- The single conjunction of 2(m+2+k+d+v) integer inequalities. -/
def toRows : Rows (m+d) ((m+2+k + (m+2+k)) + ((d+d) + (v+v))) :=
  stack (stack G.stateRows (swapRows G.stateRows))
    (stack (tight G.updateRows) (tight G.linkRows))

theorem toRows_iff (x y : Vec (m+d)) :
    G.toRows.Step x y ↔ G.Encoded (unpack x) (unpack y) := by
  rw [toRows, stack_iff, stack_iff, swapRows_iff, stateRows_iff, stateRows_iff,
    stack_iff, tight_iff, tight_iff]
  change _ ∧
    (∀ i, (unpack y).2 i - ((∑ j, G.L i j * (unpack x).2 j) +
      ∑ e, (unpack x).1 e * G.offset e i) = 0) ∧
    (∀ u, flow G.dst (unpack x).1 u - flow G.src (unpack y).1 u = 0) ↔ _
  simp only [sub_eq_zero, Encoded]
  exact ⟨fun ⟨⟨⟨h1, h3⟩, h2, h4⟩, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
         fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨⟨h1, h3⟩, h2, h4⟩, h5⟩⟩

private theorem pack_step {x y : Point m d} (h : G.Encoded x y) :
    G.toRows.Step (pack x) (pack y) := by
  rw [toRows_iff, unpack_pack, unpack_pack]
  exact h

private theorem map_cycle {A B : Type} {R : A → A → Prop} {T : B → B → Prop}
    (f : A → B) (map : ∀ {x y}, R x y → T (f x) (f y)) (h : Cycle R) :
    Cycle T := by
  have lift {x y : A} (w : Walk R x y) : Walk T (f x) (f y) := by
    induction w with
    | nil => exact .nil _
    | cons e _ ih => exact .cons (map e) ih
  obtain ⟨x, y, e, w⟩ := h
  exact ⟨f x, f y, map e, lift w⟩

private theorem map_run {A B : Type} {R : A → A → Prop} {T : B → B → Prop}
    (f : A → B) (map : ∀ {x y}, R x y → T (f x) (f y)) (h : Nontermination R) :
    Nontermination T := by
  obtain ⟨_, x, _, run⟩ := h
  exact ⟨f (x 0), f ∘ x, rfl, fun i => map (run i)⟩

theorem rows_cycle_iff : Cycle G.toRows.Step ↔ Cycle G.Edge := by
  rw [← G.cycle_iff]
  exact ⟨map_cycle unpack (fun h => (G.toRows_iff _ _).mp h),
    map_cycle pack G.pack_step⟩

theorem rows_nontermination_iff : Nontermination G.toRows.Step ↔ Nontermination G.Edge := by
  rw [← G.nontermination_iff]
  exact ⟨map_run unpack (fun h => (G.toRows_iff _ _).mp h),
    map_run pack G.pack_step⟩

theorem rows_two_successors (bound : G.Binary) {x y z w : Vec (m+d)}
    (hy : G.toRows.Step x y) (hz : G.toRows.Step x z) (hw : G.toRows.Step x w) :
    y = z ∨ y = w ∨ z = w := by
  have inj : Function.Injective (@unpack m d) :=
    Function.LeftInverse.injective pack_unpack
  have h := G.two_successors bound ((G.toRows_iff _ _).mp hy)
    ((G.toRows_iff _ _).mp hz) ((G.toRows_iff _ _).mp hw)
  exact h.imp (fun e => inj e) (fun t => t.imp (fun e => inj e) (fun e => inj e))

end Graph

end SLC.Selectors
