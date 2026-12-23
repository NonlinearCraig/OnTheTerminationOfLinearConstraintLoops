import SLC.Example5Path

/-!
Adapted from the project's research/lean54-extra/Extra/FalseFunds.lean.

# Paying for a finite path and preserving its reported states

All guards hold on the two funding coordinates as well as the fourteen data
coordinates. The terminal selector can be any edge leaving the final vertex.
-/

namespace SLC.Example5

open Finset
open SLC.BudgetRows (funded)
open SLC.Selectors (Graph Node pack hot)

variable {m v d k n : ℕ} {G : Graph v m d k} (p q : Fin v) (w : Vec d)

/-- Encode a state with its two budgets and a selector for its next edge. -/
def point (e : Fin m) (x : Vec d) (u : Vec 2) : Vec (m+(d+2)) :=
  pack (hot e,Fin.append x u)

private theorem dot_append (a x : Vec d) (b u : Vec 2) :
    (∑ i, Fin.append a b i * Fin.append x u i) =
      (∑ i, a i * x i) + ∑ j, b j * u j := by
  rw [Fin.sum_univ_add (a := d) (b := 2)]
  simp only [Fin.append_left, Fin.append_right]

private theorem dot_hot (i : Fin 2) (u : Vec 2) : (∑ j, hot i j * u j) = u i := by
  simp [hot,ite_mul]

private theorem guard_append (x : Vec d) (u : Vec 2) :
    (funded G p q w).Guard (Fin.append x u) ↔ G.Guard x ∧ ∀ i, 0 ≤ u i := by
  unfold Graph.Guard
  rw [Fin.forall_fin_add]
  simp only [funded,Fin.append_left,Fin.append_right,dot_append,Pi.zero_apply,zero_mul,
    sum_const_zero,add_zero,zero_add,dot_hot]

private def changeAt (G : Graph v m d k) (e : Fin m) (x : Vec d) : Vec 2 :=
  fun j => (∑ i, -3 * w i * x i) + (funded G p q w).offset e (Fin.natAdd d j)

private theorem update_append {x y : Vec d} {u u' : Vec 2} {e : Fin m} :
    (funded G p q w).Update e (Fin.append x u) (Fin.append y u') ↔
    G.Update e x y ∧ (∀ j, 0 ≤ u j) ∧ (∀ j, 0 ≤ u' j) ∧
      ∀ j, u' j = u j + changeAt p q w G e x j := by
  rw [Graph.Update,guard_append,guard_append,Fin.forall_fin_add]
  simp only [changeAt,funded,Fin.append_left,Fin.append_right,dot_append,Pi.zero_apply,
    zero_mul,sum_const_zero,add_zero,dot_hot]
  constructor
  · rintro ⟨⟨a,b⟩,⟨c,d'⟩,g,r⟩
    refine ⟨⟨a,c,g⟩,b,d',fun j => ?_⟩
    rw [r j]
    ac_rfl
  · rintro ⟨⟨a,c,g⟩,b,d',r⟩
    refine ⟨⟨a,b⟩,⟨c,d'⟩,g,fun j => ?_⟩
    rw [r j]
    ac_rfl

/-- Compute a sufficient lower bound on both initial budgets by induction
backwards along a finite path, with arbitrary requested terminal reserves. -/
theorem pay {x y : Node v d} (path : Timed G.Edge n x y) (reserve : Vec 2) :
    ∃ initial : Vec 2, ∀ u : Vec 2, (∀ j, initial j ≤ u j) →
      ∃ u' : Vec 2, (∀ j, reserve j ≤ u' j) ∧ ∀ f, G.src f = y.1 →
        ∃ e, G.src e = x.1 ∧ Timed (funded G p q w).toRows.Step n
          (point e x.2 u) (point f y.2 u') := by
  induction path with
  | nil => exact ⟨reserve,fun u h => ⟨u,h,fun f hf => ⟨f,hf,.nil _⟩⟩⟩
  | @cons r x z y edge _ ih =>
    obtain ⟨e,he,hz,update⟩ := edge
    obtain ⟨B,tail⟩ := ih
    let c := changeAt p q w G e x.2
    refine ⟨fun i => max 0 (max 0 (B i) - c i),fun u h => ?_⟩
    have now (i : Fin 2) := max_le_iff.mp (h i)
    let u₁ : Vec 2 := fun j => u j + c j
    have enough (i : Fin 2) : 0 ≤ u₁ i ∧ B i ≤ u₁ i := by
      have h' := (now i).2
      dsimp only [u₁]
      omega
    obtain ⟨u',hu',lift⟩ := tail u₁ (fun i => (enough i).2)
    refine ⟨u',hu',fun f hf => ?_⟩
    obtain ⟨g,hg,rest⟩ := lift f hf
    refine ⟨e,he,.cons ?_ rest⟩
    rw [Graph.toRows_iff,point,point,Selectors.unpack_pack,Selectors.unpack_pack,
      Graph.encoded_hot,update_append]
    exact ⟨⟨update,fun j => (now j).1,fun j => (enough j).1,fun _ => rfl⟩,hz.trans hg.symm⟩

/-- Projection of any concrete encoded edge, independent of the current
budgets or which next selector the edge chooses. -/
theorem project {e : Fin m} {x : Vec d} {u : Vec 2} {Y : Vec (m+(d+2))}
    (h : (funded G p q w).toRows.Step (point e x u) Y) :
    ∃ f y u', Y = point f y u' ∧ G.Edge (G.src e,x) (G.src f,y) := by
  let F := funded G p q w
  let y := (Selectors.unpack (m := d) (d := 2) (Selectors.unpack (m := m) (d := d+2) Y).2).1
  let u' := (Selectors.unpack (m := d) (d := 2) (Selectors.unpack (m := m) (d := d+2) Y).2).2
  rw [Graph.toRows_iff,point,Selectors.unpack_pack] at h
  obtain ⟨i,f,hi,hf,hu,link⟩ := (F.encoded_iff _ _).mp h
  have eq : e = i := Selectors.hot_injective hi
  subst i
  have join : Fin.append y u' = (Selectors.unpack (m := m) (d := d+2) Y).2 :=
    Selectors.pack_unpack _
  refine ⟨f,y,u',?_,e,rfl,link,?_⟩
  · rw [point,join,← hf]
    exact (Selectors.pack_unpack Y).symm
  · change F.Update e (Fin.append x u) (Selectors.unpack (m := m) (d := d+2) Y).2 at hu
    rw [← join] at hu
    exact ((update_append p q w).mp hu).1

end SLC.Example5
