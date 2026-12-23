import SLC.Paper.FieldBoundsTest

/-!
# Primitive recursion on the common-denominator challenge

Adapt the signed arithmetic in SLC.ReachableBoundsPR to multiply each
right side, each constant and the unit drop by the path denominator.
-/
namespace SLC.FieldBounds

open Coding (Input entry pick evalDot)
open ReachableBounds (Instance Candidate)
open Primrec

variable {α : Type} [Primcodable α]

private theorem prAll {n : α → ℕ} {P : α → ℕ → Prop} (hn : Primrec n)
    (hp : PrimrecPred fun q : α × ℕ => P q.1 q.2) :
    PrimrecPred fun a => ∀ i < n a, P a i := by
  have rel : PrimrecRel fun i a => P a i := hp.comp (snd.pair fst)
  exact (rel.forall_mem_list.comp (list_range.comp hn) .id).of_eq fun _ => by simp

private theorem prEx {n : α → ℕ} {P : α → ℕ → Prop} (hn : Primrec n)
    (hp : PrimrecPred fun q : α × ℕ => P q.1 q.2) :
    PrimrecPred fun a => ∃ i < n a, P a i := by
  have rel : PrimrecRel fun i a => P a i := hp.comp (snd.pair fst)
  exact (rel.exists_mem_list.comp (list_range.comp hn) .id).of_eq fun _ => by simp

private theorem prPick : Primrec₂ pick := by
  have sub : Primrec₂ fun (_ : ℕ × ℕ) (t : ℕ) => t.unpair.2 :=
    (snd.comp unpair).comp₂ .right
  exact fst.comp (unpair.comp (nat_iterate snd fst sub))

/-- We only need integer values as formal differences of computed naturals. -/
private def SignedPR (f : α → ℤ) : Prop :=
  ∃ g h : α → ℕ, Primrec g ∧ Primrec h ∧ ∀ x, f x = (g x : ℤ) - h x

private theorem prEntry {u i : α → ℕ} (hu : Primrec u) (hi : Primrec i) :
    SignedPR fun a => entry (u a) (i a) := by
  have p := unpair.comp (prPick.comp hu hi)
  exact ⟨_, _, fst.comp p, snd.comp p, fun _ => rfl⟩

private theorem SignedPR.add {f g : α → ℤ} (hf : SignedPR f) (hg : SignedPR g) :
    SignedPR fun x => f x + g x := by
  obtain ⟨a,b,ha,hb,h⟩ := hf
  obtain ⟨c,d,hc,hd,k⟩ := hg
  refine ⟨_, _, nat_add.comp ha hc, nat_add.comp hb hd, fun x => ?_⟩
  simp only [h, k, Nat.cast_add]
  omega

private theorem SignedPR.mul {f g : α → ℤ} (hf : SignedPR f) (hg : SignedPR g) :
    SignedPR fun x => f x * g x := by
  obtain ⟨a,b,ha,hb,h⟩ := hf
  obtain ⟨c,d,hc,hd,k⟩ := hg
  refine ⟨_, _, nat_add.comp (nat_mul.comp ha hc) (nat_mul.comp hb hd),
    nat_add.comp (nat_mul.comp ha hd) (nat_mul.comp hb hc), fun x => ?_⟩
  simp only [h, k, Nat.cast_add, Nat.cast_mul]
  ring

private theorem SignedPR.le {f g : α → ℤ} (hf : SignedPR f) (hg : SignedPR g) :
    PrimrecPred fun x => f x ≤ g x := by
  obtain ⟨a,b,ha,hb,h⟩ := hf
  obtain ⟨c,d,hc,hd,k⟩ := hg
  apply (nat_le.comp (nat_add.comp ha hd) (nat_add.comp hc hb)).of_eq
  intro x
  rw [h, k]
  omega

private theorem prSum {n : α → ℕ} (hn : Primrec n) {f : α × ℕ → ℕ} (hf : Primrec f) :
    Primrec fun x => ∑ i ∈ Finset.range (n x), f (x,i) := by
  have step : Primrec₂ fun (x : α) (r : ℕ × ℕ) => r.2 + f (x, r.1) :=
    Primrec₂.mk (nat_add.comp (snd.comp snd) (hf.comp (fst.pair (fst.comp snd))))
  apply (nat_rec' hn (const 0) step).of_eq
  intro x
  induction n x with
  | zero => simp
  | succ k ih => simp [Finset.sum_range_succ, ih]

private theorem prDot {d a u : α → ℕ} (hd : Primrec d) (ha : Primrec a) (hu : Primrec u) :
    SignedPR fun x => evalDot (d x) (a x) (u x) := by
  have prod : SignedPR fun q : α × ℕ => entry (a q.1) q.2 * entry (u q.1) q.2 :=
    (prEntry (ha.comp fst) snd).mul (prEntry (hu.comp fst) snd)
  obtain ⟨g,h,hg,hh,he⟩ := prod
  refine ⟨_, _, prSum hd hg, prSum hd hh, fun x => ?_⟩
  rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => he (x,i))


private theorem literal {n : α → ℕ} (h : Primrec n) : SignedPR fun a => (n a : ℤ) :=
  ⟨_,_,h,const 0,by simp⟩

private theorem prScale {q : α → ℕ} (hq : Primrec q) :
    SignedPR fun a => (q a : ℤ) + 1 :=
  (literal hq).add (literal (const 1))

private theorem prStart {z : α → Instance} {q x : α → ℕ} (hz : Primrec z)
    (hq : Primrec q) (hx : Primrec x) :
    PrimrecPred fun a => initial (z a) (q a) (x a) := by
  unfold initial
  apply prAll (fst.comp (snd.comp hz))
  have coeff := snd.comp (snd.comp (hz.comp (fst (β := ℕ))))
  have d := fst.comp (fst.comp (hz.comp (fst (β := ℕ))))
  exact ((prEntry (snd.comp coeff) snd).mul (prScale (hq.comp fst))).le
    (prDot d (prPick.comp (fst.comp coeff) snd) (hx.comp fst))

private theorem prRows {p : α → Input} {q x y : α → ℕ}
    (hp : Primrec p) (hq : Primrec q) (hx : Primrec x) (hy : Primrec y) :
    PrimrecPred fun a => holds (p a) (q a) (x a) (y a) := by
  unfold holds
  apply prAll (fst.comp (snd.comp hp))
  have coeff := snd.comp (snd.comp (hp.comp (fst (β := ℕ))))
  have d := fst.comp (hp.comp (fst (β := ℕ)))
  exact ((prEntry (snd.comp (snd.comp coeff)) snd).mul (prScale (hq.comp fst))).le
    ((prDot d (prPick.comp (fst.comp coeff) snd) (hx.comp fst)).add
      (prDot d (prPick.comp (fst.comp (snd.comp coeff)) snd) (hy.comp fst)))

private theorem prValue {d A b q i x : α → ℕ} (hd : Primrec d) (hA : Primrec A)
    (hb : Primrec b) (hq : Primrec q) (hi : Primrec i) (hx : Primrec x) :
    SignedPR fun a => value (d a) (A a) (b a) (q a) (i a) (x a) :=
  ((prEntry hb hi).mul (prScale hq)).add (prDot hd (prPick.comp hA hi) hx)

private theorem prPhase {d A b N q i x y : α → ℕ} (hd : Primrec d) (hA : Primrec A)
    (hb : Primrec b) (hN : Primrec N) (hq : Primrec q) (hi : Primrec i) (hx : Primrec x) (hy : Primrec y) :
    PrimrecPred fun a => phase (d a) (A a) (b a) (N a) (q a) (x a) (y a) (i a) := by
  have zero : SignedPR fun _ : α => (0 : ℤ) := literal (const 0)
  have z : SignedPR fun _ : α × ℕ => (0 : ℤ) := literal (const 0)
  have v (x : α → ℕ) (h : Primrec x) :
      SignedPR fun a : α × ℕ => value (d a.1) (A a.1) (b a.1) (q a.1) a.2 (x a.1) :=
    prValue (hd.comp fst) (hA.comp fst) (hb.comp fst) (hq.comp fst) snd (h.comp fst)
  unfold phase
  refine (zero.le (prValue hd hA hb hq hi hx)).and (PrimrecPred.and ?_ ?_)
  · exact prAll hi ((v x hx).le z)
  · exact prAll (nat_add.comp hi (const 1)) ((((prScale (hN.comp fst)).mul (prScale (hq.comp fst))).add (v y hy)).le (v x hx))


theorem prefix_pr {z : α → Instance} {k : α → ℕ} {c : α → Candidate} {j q w : α → ℕ}
    (hz : Primrec z) (hk : Primrec k) (hc : Primrec c) (hj : Primrec j) (hq : Primrec q)
    (hw : Primrec w) :
    PrimrecPred fun a => prefixTest (z a) (k a) (c a) (j a) (q a) (w a) := by
  have pp := fst.comp hz
  have init := prStart hz hq (prPick.comp hw (const 0))
  have steps : PrimrecPred fun a => ∀ i < j a + 1, holds (z a).1 (q a)
      (pick (w a) i) (pick (w a) (i+1)) := by
    apply prAll (nat_add.comp hj (const 1))
    exact prRows (pp.comp fst) (hq.comp fst) (prPick.comp (hw.comp fst) snd)
      (prPick.comp (hw.comp fst) (nat_add.comp snd (const 1)))
  unfold prefixTest
  simp_rw [imp_iff_not_or] at steps ⊢
  refine (init.and steps).not.or ?_
  apply prEx (nat_add.comp hk (const 1))
  exact prPhase ((fst.comp pp).comp fst) ((fst.comp hc).comp fst)
    ((fst.comp (snd.comp hc)).comp fst) ((snd.comp (snd.comp hc)).comp fst)
    (hq.comp fst) snd ((prPick.comp hw hj).comp fst)
    ((prPick.comp hw (nat_add.comp hj (const 1))).comp fst)

end SLC.FieldBounds

