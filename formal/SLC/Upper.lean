import SLC.Certificates

/-!
# Proposition 8 in Mathlib's computability model

The code includes dimension, row count and all integer entries. A single
primitive recursive predicate works uniformly over those codes. We prove
this separately from the Boolean implementation in FinitePath.
-/

namespace SLC.Coding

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

private theorem prCap : Primrec₂ cap := by
  have step : Primrec₂ fun (q : ℕ × ℕ) (r : ℕ × ℕ) => Nat.pair q.1 r.2 :=
    Primrec₂.natPair.comp₂ (fst.comp₂ .left) (snd.comp₂ .right)
  exact nat_rec' snd (const 0) step

private theorem prState {z w t : α → ℕ}
    (hz : Primrec z) (hw : Primrec w) (ht : Primrec t) :
    Primrec fun a => stateCode (z a) (w a) (t a) :=
  nat_casesOn ht hz (prPick.comp₂ (hw.comp₂ .left) .right)

private theorem prPow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

private theorem prLimit : Primrec fun a : (Input × ℕ) × ℕ => limit a.1.1 a.1.2 a.2 := by
  have hp : Primrec fun a : (Input × ℕ) × ℕ => a.1.1 := fst.comp fst
  have hz : Primrec fun a : (Input × ℕ) × ℕ => a.1.2 := snd.comp fst
  have coeff := snd.comp (snd.comp hp)
  have d := fst.comp hp
  have r := fst.comp (snd.comp hp)
  have u := nat_add.comp hz (const 1)
  have a := nat_mul.comp d (nat_mul.comp (fst.comp coeff) u)
  have b := nat_mul.comp d (nat_mul.comp (fst.comp (snd.comp coeff)) u)
  have radius := nat_add.comp (snd.comp (snd.comp coeff)) (nat_add.comp a b)
  have l := prPow.comp (nat_add.comp (nat_mul.comp (const 2) radius) (const 1))
    (nat_mul.comp snd r)
  have m := nat_add.comp (prPow.comp (const 2) (nat_add.comp l (const 1))) hz
  exact nat_add.comp (prCap.comp (prCap.comp (Primrec₂.natPair.comp m m) d) snd) (const 1)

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

theorem test_primitive_recursive :
    PrimrecPred fun a : (Input × ℕ) × ℕ => cert a.1.1 a.1.2 a.2 := by
  unfold cert valid
  apply prEx prLimit
  apply prAll (snd.comp fst)
  apply prAll (fst.comp (snd.comp (fst.comp (fst.comp (fst.comp fst)))))
  have prefixPR : Primrec fun q : ((((Input × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1 :=
    fst.comp (fst.comp (fst.comp fst))
  have coeff := snd.comp (snd.comp (fst.comp prefixPR))
  have d := fst.comp (fst.comp prefixPR)
  have w : Primrec fun q : ((((Input × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.2 :=
    snd.comp (fst.comp fst)
  have t : Primrec fun q : ((((Input × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.1.2 := snd.comp fst
  exact (prEntry (snd.comp (snd.comp coeff)) snd).le
    ((prDot d (prPick.comp (fst.comp coeff) snd)
      (prState (snd.comp prefixPR) w t)).add
      (prDot d (prPick.comp (fst.comp (snd.comp coeff)) snd) (prPick.comp w t)))

def NT (p : Input) := Nontermination (system p).Step

theorem uniform_upper : Source.Sigma2 NT := by
  refine ⟨_, test_primitive_recursive.computablePred, fun p => ?_⟩
  change Nontermination (system p).Step ↔ ∃ z, ∀ n, cert p z n
  rw [Rows.nontermination_iff]
  simp only [cert_iff]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨vecCode v, by rwa [vec_code]⟩
  · rintro ⟨z, hz⟩
    exact ⟨_, hz⟩

def Pi2 {β : Type} [Primcodable β] (P : β → Prop) : Prop := Source.Sigma2 fun x => ¬ P x

theorem termination_upper : Pi2 (fun p => ¬ NT p) := by
  simpa only [Pi2, not_not] using uniform_upper

end SLC.Coding
