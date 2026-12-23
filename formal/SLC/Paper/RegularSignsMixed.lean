import SLC.Paper.RegularSignsSelected
import SLC.Paper.RegularSignsGrid

/-!
# Strict inequalities with divergent slack sums

Append one slack per original row and impose both signs of the defining
equalities. The prescribed coordinates are the slacks of strict rows.
No uniform lower bound on the input strict slacks is assumed.
-/

namespace SLC.RegularSigns
open Chain Covers
open Polynomial (Degree BoundedSum)

variable {J K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {d r m k : ℕ} {φ : K →+* ℝ}
  {A B : Fin r → Point K d →ₗ[K] K} {c : Fin r → K} {sel : J → Fin r}

theorem Minor.shift_one {R : ℝ} {f : ℕ → ℝ} (hr : 0 < R) (h : Minor R 0 f) :
    Minor R 0 (fun n => f (n+1)) := by
  intro ε he
  obtain ⟨N,hN⟩ := h _ (div_pos he hr)
  refine ⟨N,fun n hn => (hN (n+1) (by omega)).trans_eq ?_⟩
  simp only [monomial,pow_zero,mul_one,pow_succ]
  rw [← mul_assoc,mul_right_comm,div_mul_cancel₀ ε hr.ne']

def slack (A B : Fin r → Point K d →ₗ[K] K) (c : Fin r → K) (x y : Point K d)
    (i : Fin r) := A i x + B i y - c i

def Mixed (A B : Fin r → Point K d →ₗ[K] K) (c : Fin r → K)
    (sel : J → Fin r) (x y : Point K d) :=
  Edge A B c x y ∧ ∀ j, c (sel j) < A (sel j) x + B (sel j) y

namespace Slack

def fst : Point K (d+r) →ₗ[K] Point K d where
  toFun x j := x (Fin.castAdd r j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def snd (d : ℕ) (i : Fin r) : Point K (d+r) →ₗ[K] K :=
  coordinate (Fin.natAdd d i)

def left (A : Fin r → Point K d →ₗ[K] K) :
    Fin r ⊕ Bool × Fin r → Point K (d+r) →ₗ[K] K :=
  Sum.elim (snd d) fun p => if p.1 then (A p.2).comp fst - snd d p.2
    else -((A p.2).comp fst - snd d p.2)

def right (B : Fin r → Point K d →ₗ[K] K) :
    Fin r ⊕ Bool × Fin r → Point K (d+r) →ₗ[K] K :=
  Sum.elim (fun _ => 0) fun p => if p.1 then (B p.2).comp fst else -((B p.2).comp fst)

def rhs (c : Fin r → K) : Fin r ⊕ Bool × Fin r → K :=
  Sum.elim (fun _ => 0) fun p => if p.1 then c p.2 else -c p.2

theorem valid (z w : Point K (d+r)) :
    Edge (left A) (right B) (rhs c) z w ↔
      Edge A B c (fst z) (fst w) ∧ ∀ i, snd d i z = slack A B c (fst z) (fst w) i := by
  constructor
  · intro h
    have exactRow (i : Fin r) : snd d i z = slack A B c (fst z) (fst w) i := by
      have a : c i ≤ (A i (fst z) - snd d i z) + B i (fst w) := h (.inr (true,i))
      have b : -c i ≤ -(A i (fst z) - snd d i z) + -B i (fst w) := h (.inr (false,i))
      unfold slack
      linarith only [a,b]
    refine ⟨fun i => ?_,exactRow⟩
    have nn : 0 ≤ snd d i z + 0 := h (.inl i)
    rw [add_zero,exactRow] at nn
    exact sub_nonneg.mp nn
  rintro ⟨h,eq⟩ (i|⟨b,i⟩)
  · change 0 ≤ snd d i z + 0
    rw [eq,add_zero]
    exact sub_nonneg.mpr (h i)
  cases b
  · change -c i ≤ -(A i (fst z) - snd d i z) + -B i (fst w)
    rw [eq,slack]
    exact le_of_eq (by ring)
  change c i ≤ (A i (fst z) - snd d i z) + B i (fst w)
  rw [eq,slack]
  exact le_of_eq (by ring)

def pack (A B : Fin r → Point K d →ₗ[K] K) (c : Fin r → K)
    (x : ℕ → Point K d) (n : ℕ) : Point K (d+r) :=
  Fin.append (x n) (slack A B c (x n) (x (n+1)))

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem fst_pack (x : ℕ → Point K d) (n : ℕ) :
    fst (r := r) (pack A B c x n) = x n := by funext j; simp [pack,fst]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem snd_pack (x : ℕ → Point K d) (n : ℕ) (i : Fin r) :
    snd d i (pack A B c x n) = slack A B c (x n) (x (n+1)) i := by
  simp [snd,coordinate,pack]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem slow_pack {x : ℕ → Point K d} (h : Slow φ x) : Slow φ (pack A B c x) := by
  rw [Slow,Fin.forall_fin_add]
  constructor
  · intro i R hr
    simpa only [pack,Fin.append_left] using h i R hr
  intro i R hr
  have pos := zero_lt_one.trans hr
  have src := h.apply (A i) R hr
  have tgt := (h.apply (B i) R hr).shift_one pos
  have last := Minor.coeff zero_lt_one (.inl hr : Earlier 1 0 R 0) (-φ (c i))
  simpa only [pack,Fin.append_right,slack,map_add,map_neg,sub_eq_add_neg,monomial,
    pow_zero,mul_one,one_pow] using (src.add tgt).add last

end Slack

variable [Fintype J]

theorem mixed_witness (ord : Monotone φ) (x : ℕ → Point K d)
    (run : ∀ n, Mixed A B c sel (x n) (x (n+1))) (slow : Slow φ x)
    (div : ∀ j, ¬ BoundedSum (fun n => φ (slack A B c (x n) (x (n+1)) (sel j)))) :
    ∃ y : ℕ → Point K d, (∀ n, Mixed A B c sel (y n) (y (n+1))) ∧
      ∀ a : Point K d →ₗ[K] K, Degree (d+r+1) (fun n => a (y n)) := by
  have edges (n : ℕ) : Edge (Slack.left A) (Slack.right B) (Slack.rhs c)
      (Slack.pack A B c x n) (Slack.pack A B c x (n+1)) := by
    rw [Slack.valid,Slack.fst_pack,Slack.fst_pack]
    exact ⟨(run n).1,Slack.snd_pack x n⟩
  obtain ⟨z,hz,pos,deg⟩ := affine_prescribed ord (fun j => Slack.snd d (sel j))
    (fun j => ⟨.inl (sel j),rfl,rfl,rfl⟩) _ edges (Slack.slow_pack slow)
    (fun j => by simpa only [Slack.snd_pack] using div j)
  refine ⟨fun n => Slack.fst (z n),fun n => ?_,fun a => deg (a.comp Slack.fst)⟩
  obtain ⟨e,eq⟩ := (Slack.valid _ _).mp (hz n)
  refine ⟨e,fun j => sub_pos.mp ?_⟩
  exact (pos j n).trans_eq (eq _)

theorem mixed_stabilizes (ord : Monotone φ)
    (produce : Nontermination (Mixed A B c sel) →
      ∃ x : ℕ → Point K d, (∀ n, Mixed A B c sel (x n) (x (n+1))) ∧ Slow φ x ∧
        ∀ j, ¬ BoundedSum (fun n => φ (slack A B c (x n) (x (n+1)) (sel j))))
    (F : Fin m → Test d) : Stabilizes (Mixed A B c sel) F := by
  intro nt
  obtain ⟨x,hx,slow,div⟩ := produce nt
  obtain ⟨y,hy,deg⟩ := mixed_witness ord x hx slow div
  have reg : Tail y := ⟨0,fun j => (deg (coordinate j)).split⟩
  exact ⟨y,hy,fun i => reg.signs (F i)⟩

theorem mixed_terminating_cover (ord : Monotone φ)
    (produce : Nontermination (Mixed A B c sel) →
      ∃ x : ℕ → Point K d, (∀ n, Mixed A B c sel (x n) (x (n+1))) ∧ Slow φ x ∧
        ∀ j, ¬ BoundedSum (fun n => φ (slack A B c (x n) (x (n+1)) (sel j))))
    (F : Fin m → Test d) (U : Fin k → (Fin m → Sign) → Prop)
    (cover : ∀ x y, Mixed A B c sel x y → ∃ a, member F (U a) x y)
    (terminates : ∀ a, ¬Nontermination (member (K := K) F (U a))) :
    ¬Nontermination (Mixed A B c sel) :=
  Covers.terminating_cover _ F U (mixed_stabilizes ord produce F) cover terminates

end SLC.RegularSigns
