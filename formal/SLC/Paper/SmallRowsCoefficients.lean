import SLC.Paper.SmallRowsArith

/-! Primitive recursive lookup of individual entries. -/

namespace RC3.SmallRows.PR
open Primrec Axis

variable {α β γ δ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable δ]

theorem bySum {i : α → β ⊕ γ} (hi : Primrec i) (f : α → β ⊕ γ → δ)
    (l : Primrec fun z : α × β => f z.1 (.inl z.2))
    (r : Primrec fun z : α × γ => f z.1 (.inr z.2)) :
    Primrec fun a => f a (i a) := by
  have a : Primrec₂ (fun x y => f x (.inl y)) := Primrec₂.mk l
  have b : Primrec₂ (fun x y => f x (.inr y)) := Primrec₂.mk r
  exact (sumCasesOn hi a b).of_eq fun x => by cases i x <;> rfl

theorem byFinite [Fintype β] [Inhabited γ] {i : α → β} (hi : Primrec i)
    (f : α → β → γ) (h : ∀ b, Primrec fun a => f a b) :
    Primrec fun a => f a (i a) := by
  classical
  have aux (s : Finset β) :
      ∃ g : α → γ, Primrec g ∧ ∀ x, i x ∈ s → g x = f x (i x) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_,const default,by simp⟩
    | @insert b s _ ih =>
      obtain ⟨g,hg,k⟩ := ih
      refine ⟨_,Primrec.ite (Primrec.eq.comp hi (const b)) (h b) hg,?_⟩
      intro x hx
      by_cases e : i x = b
      · simp [e]
      · rw [if_neg e]
        apply k
        simpa [e] using hx
  obtain ⟨g,hg,k⟩ := aux Finset.univ
  exact hg.of_eq fun x => k x (Finset.mem_univ _)

variable {i j : α → Col ℕ} {a : α → Axis} {b : α → Bool} {n : α → ℕ}

theorem unit_pr (hi : Primrec i) (hj : Primrec j) : Primrec fun x => unit (i x) (j x) :=
  Primrec.ite (Primrec.eq.comp hj hi) (const _) (const _)

theorem data_pr (ha : Primrec a) (hj : Primrec j) : Primrec fun x => data (a x) (j x) :=
  unit_pr (sumInr.comp (sumInl.comp ha)) hj

theorem money_pr (hb : Primrec b) (hj : Primrec j) : Primrec fun x => money (b x) (j x) :=
  unit_pr (sumInr.comp (sumInr.comp hb)) hj

theorem guard_pr (hi : Primrec i) (hj : Primrec j) : Primrec fun x => guard (i x) (j x) := by
  apply bySum hi (fun x c => guard c (j x))
  · exact unit_pr (sumInl.comp snd) (hj.comp fst)
  · apply byFinite (i := fun x : α × (Axis ⊕ Bool) => x.2) snd
      (fun x z => guard (.inr z) (j x.1))
    rintro (a|b)
    · simp only [guard]
      split
      · exact data_pr (const _) (hj.comp fst)
      · exact const _
    · exact unit_pr (const _) (hj.comp fst)

theorem shear_pr (ha : Primrec a) (hj : Primrec j) :
    Primrec fun x => rowShear (a x) (j x) := by
  apply byFinite ha (fun x p => rowShear p (j x))
  intro p
  cases p <;> first | exact const _ | exact scale 2 (data_pr (const _) hj)

theorem mass_pr (hj : Primrec j) : Primrec fun x => sumMass (j x) :=
  plus (plus (plus (plus (plus (plus (plus (plus (plus
    (data_pr (const x0) hj) (data_pr (const y0) hj))
    (data_pr (const x1) hj)) (data_pr (const y1) hj))
    (data_pr (const x2) hj)) (data_pr (const y2) hj))
    (data_pr (const c0) hj)) (data_pr (const r0) hj))
    (data_pr (const c1) hj)) (data_pr (const r1) hj)

theorem select_pr {w : α → Pick ℕ → ℤ}
    (hw : Primrec fun z : α × Pick ℕ => w z.1 z.2) (hj : Primrec j) :
    Primrec fun x => select (w x) (j x) :=
  bySum hj (fun x c => select (w x) c) hw (const _)

theorem count_pr (hj : Primrec j) : Primrec fun x => count (j x) :=
  select_pr (w := fun _ _ => 1) (const _) hj

theorem offset_pr {u : α → D} (hu : Primrec u) (ha : Primrec a) :
    Primrec fun x => offset (u x) (a x) := by
  apply byFinite ha (fun x p => offset (u x) p)
  have d := unpackD_pr.comp hu
  have x := fst.comp d
  have y := fst.comp (snd.comp d)
  have z := fst.comp (snd.comp (snd.comp d))
  have c := fst.comp (snd.comp (snd.comp (snd.comp d)))
  have r := snd.comp (snd.comp (snd.comp (snd.comp d)))
  intro p
  cases p
  · exact fst.comp x
  · exact fst.comp x
  · exact snd.comp x
  · exact fst.comp y
  · exact fst.comp y
  · exact snd.comp y
  · exact fst.comp z
  · exact fst.comp z
  · exact snd.comp z
  · exact fst.comp c
  · exact snd.comp c
  · exact fst.comp r
  · exact snd.comp r

variable (f : Family)

theorem label_pr (hn : Primrec n) (ha : Primrec a) (hj : Primrec j) :
    Primrec fun x => label (f.s (n x)) (a x) (j x) := by
  apply select_pr (w := fun x e => offset (f.s (n x) e.1 e.2).2 (a x)) _ hj
  exact offset_pr (snd.comp (f.s_pr.comp ((hn.comp fst).pair snd))) (ha.comp fst)

theorem src_pr (hn : Primrec n) (hj : Primrec j) :
    Primrec fun x => flow Prod.fst (n x) (j x) := by
  apply select_pr (w := fun x e => if e.1 = n x then 1 else 0) _ hj
  exact Primrec.ite (Primrec.eq.comp (fst.comp snd) (hn.comp fst)) (const _) (const _)

theorem dst_pr {v : α → ℕ} (hn : Primrec n) (hv : Primrec v) (hj : Primrec j) :
    Primrec fun x => flow (target (f.s (n x))) (v x) (j x) := by
  apply select_pr (w := fun x e => if (f.s (n x) e.1 e.2).1 = v x then 1 else 0) _ hj
  exact Primrec.ite (Primrec.eq.comp (fst.comp (f.s_pr.comp ((hn.comp fst).pair snd)))
    (hv.comp fst)) (const _) (const _)

theorem hit_pr (hn : Primrec n) (hb : Primrec b) (hj : Primrec j) :
    Primrec fun x => unit (.inl (mark (f.p (n x)) (f.q (n x)) (b x),false)) (j x) := by
  have h : Primrec fun x => mark (f.p (n x)) (f.q (n x)) (b x) :=
    Primrec.ite (Primrec.eq.comp hb (const true)) (f.q_pr.comp hn) (f.p_pr.comp hn)
  exact unit_pr (sumInl.comp (h.pair (const false))) hj

variable {q : α → Equation ℕ} {u : α → Index ℕ}

theorem left_pr (hn : Primrec n) (hq : Primrec q) (hj : Primrec j) :
    Primrec fun x => left (f.s (n x)) (f.p (n x)) (f.q (n x)) (q x) (j x) := by
  let L := fun x e => left (f.s (n x)) (f.p (n x)) (f.q (n x)) e (j x)
  apply bySum hq L
  · apply byFinite snd (fun z p => L z.1 (.inl p))
    rintro (_|_)
    · exact count_pr (hj.comp fst)
    · exact const _
  · apply bySum snd (fun z e => L z.1 (.inr e))
    · exact dst_pr f (hn.comp (fst.comp fst)) snd (hj.comp (fst.comp fst))
    · apply bySum snd (fun (z : (α × (ℕ ⊕ Axis ⊕ Bool)) × (Axis ⊕ Bool)) e => L z.1.1 (.inr (.inr e)))
      · have hj' : Primrec fun z : ((α × (ℕ ⊕ Axis ⊕ Bool)) × (Axis ⊕ Bool)) × Axis =>
            j z.1.1.1 := hj.comp (fst.comp (fst.comp fst))
        exact minus (plus (plus (data_pr snd hj') (shear_pr snd hj'))
          (label_pr f (hn.comp (fst.comp (fst.comp fst))) snd hj'))
      · have hj' : Primrec fun z : ((α × (ℕ ⊕ Axis ⊕ Bool)) × (Axis ⊕ Bool)) × Bool => j z.1.1.1 := hj.comp (fst.comp (fst.comp fst))
        exact sub (sub (scale 3 (mass_pr hj')) (money_pr snd hj'))
          (scale 3 (hit_pr f (hn.comp (fst.comp (fst.comp fst))) snd hj'))

theorem right_pr (hq : Primrec q) (hj : Primrec j) :
    Primrec fun x => right (q x) (j x) := by
  apply bySum hq (fun x e => right e (j x))
  · apply byFinite snd (fun z p => right (.inl p) (j z.1))
    rintro (_|_)
    · exact const _
    · exact count_pr (hj.comp fst)
  · apply bySum snd (fun z e => right (.inr e) (j z.1))
    · exact minus (src_pr snd (hj.comp (fst.comp fst)))
    · apply bySum snd (fun (z : (α × (ℕ ⊕ Axis ⊕ Bool)) × (Axis ⊕ Bool)) e => right (.inr (.inr e)) (j z.1.1))
      · exact data_pr snd (hj.comp (fst.comp (fst.comp fst)))
      · exact plus (scale 3 (mass_pr (hj.comp (fst.comp (fst.comp fst)))))
          (money_pr snd (hj.comp (fst.comp (fst.comp fst))))

theorem constant_pr (hq : Primrec q) : Primrec fun x => constant (q x) := by
  apply bySum hq (fun _ e => constant e)
  · exact const _
  · apply bySum snd (fun _ e => constant (.inr e))
    · exact const _
    · apply bySum snd (fun _ e => constant (V := ℕ) (.inr (.inr e)))
      · exact const _
      · exact const _

theorem sign_pr {w : α → Form ℕ} (hb : Primrec b) (hw : Primrec fun x => w x (j x)) :
    Primrec fun x => sign (b x) (w x) (j x) := by
  apply (Primrec.ite (Primrec.eq.comp hb (const true)) (minus hw) hw).of_eq
  intro x
  cases b x <;> rfl

theorem A_pr (hn : Primrec n) (hu : Primrec u) (hj : Primrec j) :
    Primrec fun x => A (f.s (n x)) (f.p (n x)) (f.q (n x)) (u x) (j x) := by
  let H := fun x e => A (f.s (n x)) (f.p (n x)) (f.q (n x)) e (j x)
  apply bySum hu H
  · apply byFinite (fst.comp snd) (fun z p => H z.1 (.inl (p,z.2.2)))
    rintro (_|_)
    · exact guard_pr (snd.comp snd) (hj.comp fst)
    · exact const _
  · exact sign_pr (j := fun z => j z.1)
      (w := fun z => left (f.s (n z.1)) (f.p (n z.1)) (f.q (n z.1)) z.2.2)
      (fst.comp snd) (left_pr f (hn.comp fst) (snd.comp snd) (hj.comp fst))

theorem B_pr (hu : Primrec u) (hj : Primrec j) :
    Primrec fun x => B (u x) (j x) := by
  apply bySum hu (fun x e => B e (j x))
  · apply byFinite (fst.comp snd) (fun z p => B (.inl (p,z.2.2)) (j z.1))
    rintro (_|_)
    · exact const _
    · exact guard_pr (snd.comp snd) (hj.comp fst)
  · exact sign_pr (j := fun z => j z.1) (w := fun z => right z.2.2)
      (fst.comp snd) (right_pr (α := α × Bool × Equation ℕ) (q := fun z => z.2.2) (j := fun z => j z.1) (snd.comp snd) (hj.comp fst))

theorem rhs_pr (hu : Primrec u) : Primrec fun x => rhs (u x) := by
  apply bySum hu (fun _ e => rhs e)
  · exact const _
  · exact Primrec.ite (Primrec.eq.comp (fst.comp snd) (const true))
      (minus (constant_pr (snd.comp snd))) (constant_pr (snd.comp snd))

end RC3.SmallRows.PR
