import SLC.GridRows
import Mathlib.Algebra.BigOperators.Fin

/-!
# Disjoint waiting components

An alternative construction for the side properties of Theorem 9.
It applies to any signed selector graph. Two new vertices carry the
wait at P and the two loops at R. The first two new numerical entries
are independent nonnegative budgets. The third entry t homogenizes the
original guards. Any old edge sets t' = 1, so after one such step the
original guards hold without any assumption about their value at zero.
-/

namespace SLC.Extend

open SLC.Grid SLC.Selectors
open SLC.Budgets (Walk Cycle)

variable {m v d k n : ℕ}

private def push {α : Type} (a : α) (f : Fin n → α) : Fin (n+1) → α :=
  Fin.cons a f

@[simp] private theorem push_zero {α : Type} (a : α) (f : Fin n → α) :
    push a f 0 = a := by simp [push]

@[simp] private theorem push_succ {α : Type} (a : α) (f : Fin n → α) (i : Fin n) :
    push a f i.succ = f i := by simp [push]

private def triple {α : Type} (a b c : α) (f : Fin n → α) : Fin (n+3) → α :=
  push a (push b (push c f))

private abbrev one (n : ℕ) : Fin (n+2) := Fin.succ 0
private abbrev two (n : ℕ) : Fin (n+3) := Fin.succ (one n)
private abbrev old (i : Fin n) : Fin (n+3) := i.succ.succ.succ

/-- P is at vertex 0. R and T share vertex 1. -/
def ports (m d : ℕ) : Ports (m+3) (d+3) :=
  ⟨0, one (m+1), two m, 0, one (d+1), (Fin.succ_ne_zero _).symm⟩

private theorem cash (u w : ℤ) :
    (ports m d).cash u w = triple u w 0 0 := by
  funext i
  cases i using Fin.cases with
  | zero => simp [Ports.cash, ports, triple]
  | succ i =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      simp only [Ports.cash, ports, triple, one, Fin.succ_ne_zero, Fin.succ_inj,
        if_false, push_succ]
      cases i using Fin.cases <;> rfl

private def vertex (f : Fin m → Fin v) : Fin (m+3) → Fin (v+2) :=
  triple 0 (one v) (one v) fun e => (f e).succ.succ

private def tail (x : Vec (n+3)) : Vec n := fun i => x (old i)

private theorem dot (x z : Vec d) (t : ℤ) (y : Vec (d+3)) (hz : z = tail y) :
    (∑ i, triple 0 0 t x i * y i) = t * y (two d) + ∑ j, x j * z j := by
  subst z
  simp only [triple, Fin.sum_univ_succ, push_zero, push_succ, zero_mul, zero_add]
  rfl

private theorem pivot (x : Vec n) (i : Fin n) :
    (∑ j, hot i j * x j) = x i := by simp [hot, ite_mul]

variable (S : System v m d k)

/-- The old numerical update is independent of both new budgets and t.
The old guard rows become A x − b t ≥ 0. -/
def system : System (v+2) (m+3) (d+3) (k+2) where
  G := {
    src := vertex S.G.src
    dst := vertex S.G.dst
    L := triple (hot 0) (hot (one (d+1))) 0 fun i => triple 0 0 0 (S.G.L i)
    offset := triple (triple 2 (-1) 0 0) (triple (-2) 1 0 0)
      (triple (-4) 2 0 0) fun e => triple 0 0 1 (S.G.offset e)
    A := push (hot 0) (push (hot (one (d+1))) fun r => triple 0 0 (-S.G.b r) (S.G.A r))
    b := 0 }
  sign := triple 1 1 1 S.sign
  p := S.p
  c := old S.c
  a := old S.a

theorem withCode (p : ℕ) : (system S).withCode p = system (S.withCode p) := rfl

private theorem guard (x : Vec (d+3)) :
    (system S).G.Guard x ↔ 0 ≤ x 0 ∧ 0 ≤ x (one (d+1)) ∧
      ∀ r, S.G.b r * x (two d) ≤ ∑ j, S.G.A r j * tail x j := by
  simp only [Graph.Guard, system, Fin.forall_fin_succ, Pi.zero_apply, push_succ,
    push_zero, pivot, fun a t => dot a (tail x) t x rfl, neg_mul, neg_add_eq_sub, sub_nonneg]

private theorem linear (x : Vec (d+3)) :
    (∑ j, (system S).G.L 0 j * x j) = x 0 ∧
    (∑ j, (system S).G.L (one (d+1)) j * x j) = x (one (d+1)) ∧
    (∑ j, (system S).G.L (two d) j * x j) = 0 ∧
      ∀ i, (∑ j, (system S).G.L (old i) j * x j) = ∑ j, S.G.L i j * tail x j := by
  simp only [system, triple, push_zero, push_succ, one, two, old,
    pivot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, true_and]
  intro i
  simpa [triple] using dot (S.G.L i) (tail x) 0 x rfl

theorem loops : Loops (system S) (ports m d) := by
  refine ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cash]
    rfl
  · funext i
    simp only [system, ports, triple, one, push_zero, push_succ, Pi.neg_apply]
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases <;> rfl
  · intro i
    simp only [system, ports, triple, one, two, push_zero, push_succ]
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases <;> rfl
  · intro u w hu hw
    rw [guard, cash]
    simp only [triple, tail, old, one, two, push_zero, push_succ, Pi.zero_apply]
    simp [hu, hw]
  · intro u w
    rw [cash]
    obtain ⟨f,g,h,e⟩ := linear S (triple u w 0 0)
    intro i
    cases i using Fin.cases with
    | zero => exact f
    | succ i =>
      cases i using Fin.cases with
      | zero => exact g
      | succ i =>
        cases i using Fin.cases with
        | zero => exact h
        | succ i => simpa [tail, old, triple] using e i
  · intro u w
    rw [cash]
    rfl

private theorem cases_edge (e : Fin (m+3)) :
    e = 0 ∨ e = one (m+1) ∨ e = two m ∨ ∃ i, e = old i := by
  cases e using Fin.cases with
  | zero => exact .inl rfl
  | succ e =>
    cases e using Fin.cases with
    | zero => exact .inr (.inl rfl)
    | succ e =>
      cases e using Fin.cases with
      | zero => exact .inr (.inr (.inl rfl))
      | succ e => exact .inr (.inr (.inr ⟨e, rfl⟩))

private theorem atR (f : Fin m → Fin v) (e : Fin (m+3)) :
    vertex f e = one v ↔ e = one (m+1) ∨ e = two m := by
  rcases cases_edge e with rfl | rfl | rfl | ⟨i,rfl⟩ <;>
    simp only [vertex, triple, two, one, old, push_zero, push_succ, Fin.succ_inj,
      Fin.succ_ne_zero, eq_comm (a := (0 : Fin (_+1))) (b := Fin.succ _)] <;> simp

private theorem atP (f : Fin m → Fin v) (e : Fin (m+3)) :
    vertex f e = 0 ↔ e = 0 := by
  rcases cases_edge e with rfl | rfl | rfl | ⟨i,rfl⟩ <;>
    simp only [vertex, triple, two, one, old, push_zero, push_succ, Fin.succ_ne_zero]

private theorem atOld (f : Fin m → Fin v) (e : Fin (m+3)) (i : Fin v) :
    vertex f e = i.succ.succ ↔ ∃ j, e = old j ∧ f j = i := by
  rcases cases_edge e with rfl | rfl | rfl | ⟨i,rfl⟩ <;>
    simp only [vertex, triple, two, one, old, push_zero, push_succ, Fin.succ_inj,
      Fin.succ_ne_zero, eq_comm (a := (0 : Fin (_+1))) (b := Fin.succ _)] <;> simp

theorem isolated : Isolated (system S) (ports m d) :=
  ⟨atR S.G.src, atR S.G.dst, fun x h => ((guard S x).mp h).1,
    fun x _ => (linear S x).1.le⟩

theorem binary (h : S.G.Binary) : (system S).G.Binary := by
  intro a b c hb hc
  change vertex S.G.src a = vertex S.G.src b at hb
  change vertex S.G.src a = vertex S.G.src c at hc
  rcases cases_edge a with rfl | rfl | rfl | ⟨i,rfl⟩
  · exact .inl ((atP _ _).mp hb.symm).symm
  · rcases (atR _ _).mp hb.symm with rfl | rfl
    · exact .inl rfl
    · exact .inr (((atR _ _).mp hc.symm).imp Eq.symm Eq.symm)
  · rcases (atR _ _).mp hb.symm with rfl | rfl
    · exact .inr (((atR _ _).mp hc.symm).symm.imp Eq.symm Eq.symm)
    · exact .inl rfl
  · obtain ⟨j,rfl,ej⟩ := (atOld S.G.src b (S.G.src i)).mp hb.symm
    obtain ⟨l,rfl,el⟩ := (atOld S.G.src c (S.G.src i)).mp hc.symm
    exact (h i j l ej.symm el.symm).imp (congrArg old)
      (fun t => t.imp (congrArg old) (congrArg old))

private def extendVec (x : Vec d) : Vec (d+3) := triple 0 0 1 x

def embed (x : State m d) : State (m+3) (d+3) :=
  ((triple 0 0 0 x.1.1, extendVec x.1.2), x.2)

def project (x : State (m+3) (d+3)) : State m d :=
  ((tail x.1.1, tail x.1.2), x.2)

theorem project_embed (x : State m d) : project (embed x) = x := by
  rfl

private theorem embed_hot (e : Fin m) :
    triple 0 0 0 (hot e) = hot (old e) := by
  funext i
  rcases cases_edge i with rfl | rfl | rfl | ⟨i,rfl⟩ <;>
    simp only [hot, old, triple, one, two, push_zero, push_succ, Fin.succ_inj,
      eq_comm (a := (0 : Fin (_+1))) (b := Fin.succ _), Fin.succ_ne_zero, if_false]

private theorem tail_hot (e : Fin m) : tail (hot (old e)) = hot e := by
  rw [← embed_hot]
  rfl

private theorem hot_step {x y : State m d} {e f : Fin m}
    (hx : x.1.1 = hot e) (hy : y.1.1 = hot f) :
    S.Step 1 x y ↔ S.G.Update e x.1.2 y.1.2 ∧ S.G.dst e = S.G.src f ∧
      x.2 = S.sign e ∧ y.2 = S.sign f ∧ x.1.2 S.c - x.1.2 S.a ≤ S.p * x.2 := by
  have h : S.G.Encoded x.1 y.1 ↔ S.G.Update e x.1.2 y.1.2 ∧ S.G.dst e = S.G.src f := by
    simpa only [← hx, ← hy] using S.G.encoded_hot e f x.1.2 y.1.2
  rw [S.integer_step, h, hx, hy]
  simp [System.label, hot, ite_mul, and_assoc]

private theorem selectors {x y : State m d} (h : S.Step 1 x y) :
    ∃ e f, x.1.1 = hot e ∧ y.1.1 = hot f := by
  obtain ⟨e,f,hx,hy,_⟩ := (S.G.encoded_iff _ _).mp ((S.integer_step _ _).mp h).1
  exact ⟨e,f,hx,hy⟩

private theorem guard_embed {x : Vec d} (h : S.G.Guard x) :
    (system S).G.Guard (extendVec x) := by
  rw [guard]
  simp only [extendVec, triple, tail, old, one, two, push_zero, push_succ,
    le_refl, true_and, mul_one]
  exact h

private theorem update_embed {x y : Vec d} {e : Fin m} (h : S.G.Update e x y) :
    (system S).G.Update (old e) (extendVec x) (extendVec y) := by
  refine ⟨guard_embed S h.1, guard_embed S h.2.1, ?_⟩
  obtain ⟨a,b,c,hl⟩ := linear S (extendVec x)
  intro i
  rcases cases_edge i with rfl | rfl | rfl | ⟨j,rfl⟩
  · rw [a]
    rfl
  · rw [b]
    rfl
  · rw [c]
    rfl
  · rw [hl]
    simpa only [system, extendVec, triple, tail, old, push_succ] using h.2.2 j

private theorem old_not_R {x : State (m+3) (d+3)} {e : Fin m} (hx : x.1.1 = hot (old e)) :
    ¬AtR (ports m d) x := by
  intro h
  have hh := h.imp (fun h => hot_injective (hx.symm.trans h))
    (fun h => hot_injective (hx.symm.trans h))
  simp only [ports, old, one, two, Fin.succ_inj, Fin.succ_ne_zero, or_self] at hh

/-- Every original step lifts with both new balances fixed at zero. -/
theorem embed_step {x y : State m d} (h : S.Step 1 x y) :
    main (system S) (ports m d) (embed x) (embed y) := by
  obtain ⟨e,f,hx,hy⟩ := selectors S h
  obtain ⟨u,link,a,b,c⟩ := (hot_step S hx hy).mp h
  have lift {z : State m d} {i : Fin m} (hz : z.1.1 = hot i) :
      (embed z).1.1 = hot (old i) := by
    simp only [embed, hz, embed_hot]
  refine ⟨(hot_step _ (lift hx) (lift hy)).mpr ⟨update_embed S u, ?_, ?_, ?_, ?_⟩,
    old_not_R (lift hx), old_not_R (lift hy)⟩
  · simp only [system, vertex, triple, old, push_succ, link]
  · simpa only [system, embed, triple, old, push_succ] using a
  · simpa only [system, embed, triple, old, push_succ] using b
  · simpa only [system, embed, extendVec, triple, old, push_succ] using c

private theorem guard_project {x : Vec (d+3)} (h : (system S).G.Guard x) (t : x (two d) = 1) :
    S.G.Guard (tail x) := by
  intro r
  simpa only [t, mul_one] using ((guard S x).mp h).2.2 r

private theorem target {x y : Vec (d+3)} {e : Fin m}
    (h : (system S).G.Update (old e) x y) : y (two d) = 1 := by
  rw [h.2.2, (linear S x).2.2.1]
  rfl

private theorem update_project {x y : Vec (d+3)} {e : Fin m}
    (h : (system S).G.Update (old e) x y) (t : x (two d) = 1) :
    S.G.Update e (tail x) (tail y) := by
  refine ⟨guard_project S h.1 t, guard_project S h.2.1 (target S h), ?_⟩
  intro i
  have he := h.2.2 (old i)
  rw [(linear S x).2.2.2] at he
  simpa only [tail, system, triple, old, push_succ] using he

private abbrev X (m d : ℕ) := State (m+3) (d+3)
private def waiting (x : X m d) : Prop := x.1.1 = hot 0
private def balance (x : X m d) := x.1.2 (one (d+1))
private def ready (x : X m d) : Prop := x.1.2 (two d) = 1

private theorem split_step {x y : X m d} (h : main (system S) (ports m d) x y) :
    (waiting x ∧ waiting y ∧ 0 ≤ balance x ∧ balance y < balance x) ∨
    (¬ waiting x ∧ ¬ waiting y ∧ ready y ∧
      (ready x → S.Step 1 (project x) (project y))) := by
  obtain ⟨e,f,hx,hy⟩ := selectors _ h.1
  obtain ⟨u,link,a,b,c⟩ := (hot_step _ hx hy).mp h.1
  rcases cases_edge e with rfl | rfl | rfl | ⟨i,rfl⟩
  · have hf : f = 0 := (atP S.G.src f).mp link.symm
    subst f
    refine .inl ⟨hx, hy, ((guard S _).mp u.1).2.1, ?_⟩
    unfold balance
    rw [u.2.2, (linear S x.1.2).2.1]
    change _ + (-1 : ℤ) < _
    omega
  · exact (h.2.1 (.inl hx)).elim
  · exact (h.2.1 (.inr hx)).elim
  · have hl : vertex S.G.src f = (S.G.dst i).succ.succ := by
      simpa only [system, vertex, old, triple, push_succ] using link.symm
    obtain ⟨j,rfl,hj⟩ := (atOld _ _ _).mp hl
    have out {z : X m d} {l : Fin m} (hz : z.1.1 = hot (old l)) : ¬ waiting z :=
      fun hw => Fin.succ_ne_zero _ (hot_injective (hz.symm.trans hw))
    have proj {z : X m d} {l : Fin m} (hz : z.1.1 = hot (old l)) :
        (project z).1.1 = hot l := by simp only [project, hz, tail_hot]
    refine .inr ⟨out hx, out hy, target S u, fun ht =>
      (hot_step S (proj hx) (proj hy)).mpr
        ⟨update_project S u ht, hj.symm, ?_, ?_, ?_⟩⟩
    · simpa only [system, project, old, triple, push_succ] using a
    · simpa only [system, project, old, triple, push_succ] using b
    · exact c

private theorem avoid_wait {x : ℕ → X m d}
    (run : ∀ t, main (system S) (ports m d) (x t) (x (t+1))) (t : ℕ) :
    ¬waiting (x t) := by
  intro h
  have fall (j : ℕ) : waiting (x (t+j)) ∧ balance (x (t+j)) + j ≤ balance (x t) := by
    induction j with
    | zero => simp [h]
    | succ j ih =>
      rcases split_step S (run (t+j)) with ⟨_,hy,_,lt⟩ | ⟨hn,_⟩
      · exact ⟨hy, by rw [← Nat.add_assoc]; omega⟩
      · exact (hn ih.1).elim
  let j := (balance (x t)).toNat + 1
  obtain ⟨hw,le⟩ := fall j
  rcases split_step S (run (t+j)) with ⟨_,_,pos,_⟩ | ⟨hn,_⟩
  · unfold j at pos le
    omega
  · exact hn hw

private theorem main_nontermination :
    Nontermination (main (system S) (ports m d)) ↔ Nontermination (S.Step 1) := by
  constructor
  · rintro ⟨_,x,_,run⟩
    have follow (t : ℕ) : ready (x (t+1)) ∧
        (ready (x t) → S.Step 1 (project (x t)) (project (x (t+1)))) := by
      rcases split_step S (run t) with ⟨h,_⟩ | ⟨_,_,h⟩
      · exact (avoid_wait S run t h).elim
      · exact h
    exact ⟨_, fun t => project (x (t+1)), rfl, fun t => (follow (t+1)).2 (follow t).1⟩
  · rintro ⟨_,x,_,run⟩
    exact ⟨_, embed ∘ x, rfl, fun t => embed_step S (run t)⟩

private theorem main_cycle :
    Cycle (main (system S) (ports m d)) ↔ Cycle (S.Step 1) := by
  constructor
  · have follow {x y : X m d} (w : Walk (main (system S) (ports m d)) x y) :
        (waiting x → balance y ≤ balance x) ∧
        (¬waiting x → ready x → ready y ∧ Walk (S.Step 1) (project x) (project y)) := by
      induction w with
      | nil => exact ⟨fun _ => le_rfl, fun _ h => ⟨h, .nil _⟩⟩
      | cons e _ ih =>
        rcases split_step S e with ⟨hx,hy,_,lt⟩ | ⟨hx,hy,r,s⟩
        · exact ⟨fun _ => (ih.1 hy).trans lt.le, fun h => (h hx).elim⟩
        · exact ⟨fun h => (hx h).elim, fun _ t => ⟨(ih.2 hy r).1, .cons (s t) (ih.2 hy r).2⟩⟩
    rintro ⟨x,y,e,w⟩
    rcases split_step S e with ⟨_,hy,_,lt⟩ | ⟨_,hy,r,s⟩
    · exact (lt.not_ge ((follow w).1 hy)).elim
    · obtain ⟨t,walk⟩ := (follow w).2 hy r
      exact ⟨_,_, s t, walk⟩
  · have lift {x y : State m d} (w : Walk (S.Step 1) x y) :
        Walk (main (system S) (ports m d)) (embed x) (embed y) := by
      induction w with
      | nil => exact .nil _
      | cons e _ ih => exact .cons (embed_step S e) ih
    rintro ⟨x,y,e,w⟩
    exact ⟨_,_,embed_step S e, lift w⟩

/-- No infinite path can stay at a new vertex. On old edges the tail
starting at the second state projects to an original path. -/
theorem nontermination_iff :
    Nontermination ((system S).Step 1) ↔ Nontermination (S.Step 1) :=
  ((isolated S).nontermination_iff (loops S)).trans (main_nontermination S)

theorem cycle_iff : Cycle ((system S).Step 1) ↔ Cycle (S.Step 1) :=
  ((isolated S).cycle_iff (loops S)).trans (main_cycle S)

theorem rows_nontermination :
    Nontermination (system S).compile.Step ↔ Nontermination (S.Step 1) :=
  ((isolated S).rows_nontermination (loops S)).trans (main_nontermination S)

theorem rows_cycle : Cycle (system S).compile.Step ↔ Cycle (S.Step 1) :=
  ((isolated S).rows_cycle (loops S)).trans (main_cycle S)

end SLC.Extend
