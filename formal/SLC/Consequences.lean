import SLC.Family
import SLC.DepthUpper
import SLC.ConsequencesCertificates

/-!
# Consequences of the one-coefficient family

The paragraph following Theorem 1 and both bounds of Corollary 16.
The general reduction outputs the ordinary integer matrix code
of a member of that same family.
-/

namespace SLC.Consequences

variable {α β : Type} [Primcodable α] [Primcodable β]

/-- An enumerable target of a computable many-one reduction has an
enumerable preimage. -/
theorem re_preimage {A : α → Prop} {B : β → Prop} (red : A ≤₀ B) (h : REPred B) :
    REPred A := by
  obtain ⟨f,hf,spec⟩ := red
  have ht : REPred fun a => B (f a) := Partrec.comp h hf
  exact ht.of_eq fun a => (spec a).symm

theorem neither_re_of_complete {A : α → Prop} (h : Family.SigmaComplete A) :
    (¬REPred A) ∧ (¬REPred fun x => ¬A x) := by
  have hard := h.2 Source.membership
  refine ⟨fun he => Source.neither_re.1 (re_preimage hard he), ?_⟩
  obtain ⟨f,hf,eq⟩ := hard
  exact fun he => Source.neither_re.2
    (re_preimage ⟨f,hf,fun p => not_congr (eq p)⟩ he)

variable {n r : ℕ} {P : ℕ → Rows (n+1) (r+1)}

/-! ## No complete finite certificates on either side -/

theorem family_neither_re (h : Family.Specification P) :
    (¬REPred fun p => Nontermination (P p).Step) ∧
    (¬REPred fun p => ¬Nontermination (P p).Step) :=
  neither_re_of_complete h.nontermination

theorem general_neither_re (h : Family.Specification P) :
    (¬REPred Coding.NT) ∧ (¬REPred fun z => ¬Coding.NT z) :=
  neither_re_of_complete h.uniform.1

theorem family_no_certificates (h : Family.Specification P) :
    (¬Certifiable fun p => Nontermination (P p).Step) ∧
    (¬Certifiable fun p => ¬Nontermination (P p).Step) := by
  simpa only [certifiable_iff] using family_neither_re h

theorem general_no_certificates (h : Family.Specification P) :
    (¬Certifiable Coding.NT) ∧ (¬Certifiable fun z => ¬Coding.NT z) := by
  simpa only [certifiable_iff] using general_neither_re h

/-- Each sound verifier misses an instance of its own side. The two
verifiers may use distinct finite witness formats. -/
theorem family_incomplete (h : Family.Specification P)
    (yes : ℕ × α → Prop) (no : ℕ × β → Prop) (hy : ComputablePred yes) (hn : ComputablePred no)
    (sy : ∀ p w, yes (p,w) → Nontermination (P p).Step)
    (sn : ∀ p w, no (p,w) → ¬Nontermination (P p).Step) :
    (∃ p, Nontermination (P p).Step ∧ ∀ w, ¬yes (p,w)) ∧
    (∃ p, ¬Nontermination (P p).Step ∧ ∀ w, ¬no (p,w)) :=
  ⟨incomplete (family_no_certificates h).1 hy.to_re sy,
    incomplete (family_no_certificates h).2 hn.to_re sn⟩

private theorem restrict_checker (h : Family.Specification P)
    {test : Coding.Input × α → Prop} (ht : ComputablePred test) :
    ComputablePred fun z : ℕ × α => test ((P z.1).toInput,z.2) := by
  obtain ⟨b,hb,rfl⟩ := ComputablePred.computable_iff.mp ht
  exact ComputablePred.computable_iff.mpr
    ⟨_,hb.comp ((h.matrices.primitive.to_comp.comp Computable.fst).pair Computable.snd),rfl⟩

/-- A verifier given the entire matrix code can already be defeated
within the fixed family. Its soundness is needed only on those codes. -/
theorem missed_family_codes (h : Family.Specification P)
    (yes : Coding.Input × α → Prop) (no : Coding.Input × β → Prop)
    (hy : ComputablePred yes) (hn : ComputablePred no)
    (sy : ∀ p w, yes ((P p).toInput,w) → Coding.NT (P p).toInput)
    (sn : ∀ p w, no ((P p).toInput,w) → ¬Coding.NT (P p).toInput) :
    (∃ p, Coding.NT (P p).toInput ∧ ∀ w, ¬yes ((P p).toInput,w)) ∧
    (∃ p, ¬Coding.NT (P p).toInput ∧ ∀ w, ¬no ((P p).toInput,w)) := by
  simp only [Rows.decode_nt] at sy sn ⊢
  exact family_incomplete h _ _ (restrict_checker h hy) (restrict_checker h hn) sy sn

theorem general_incomplete (h : Family.Specification P)
    (yes : Coding.Input × α → Prop) (no : Coding.Input × β → Prop)
    (hy : ComputablePred yes) (hn : ComputablePred no)
    (sy : ∀ z w, yes (z,w) → Coding.NT z)
    (sn : ∀ z w, no (z,w) → ¬Coding.NT z) :
    (∃ z, Coding.NT z ∧ ∀ w, ¬yes (z,w)) ∧ (∃ z, ¬Coding.NT z ∧ ∀ w, ¬no (z,w)) := by
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := missed_family_codes h yes no hy hn (fun _ => sy _) (fun _ => sn _)
  exact ⟨⟨_,hp⟩,⟨_,hq⟩⟩

/-! ## Corollary 16 -/

/-- Integer termination and absence of every finite-depth rational
affine multiphase ranking. -/
def Gap {d s : ℕ} (A : Rows d s) : Prop :=
  ¬Nontermination A.Step ∧ ¬Ranking.HasDepth A.Step

def InputGap (z : Coding.Input) : Prop :=
  ¬Coding.NT z ∧ ¬Ranking.HasDepth (Coding.system z).Step

theorem gap_decode {d s : ℕ} (A : Rows d s) : InputGap A.toInput ↔ Gap A := by
  unfold InputGap Gap
  rw [A.decode_nt,A.decode_step]

theorem gap_iff (h : Family.Specification P) (p : ℕ) :
    Gap (P p) ↔ ¬Nontermination (P p).Step :=
  ⟨And.left, fun hn => ⟨hn,(h.members p).no_depth⟩⟩

/-- All members satisfy every restriction of Theorem 9, independently
of which parameters yield terminating systems. -/
theorem family_gap_complete (h : Family.Specification P) :
    Family.PiComplete fun p => Gap (P p) := by
  have eq : (fun p => Gap (P p)) = fun p => ¬Nontermination (P p).Step :=
    funext fun p => propext (gap_iff h p)
  rw [eq]
  exact h.termination

/-- The reduction uses the very same primitive recursive map as the
reduction for unrestricted termination. -/
theorem reduce_gap (h : Family.Specification P) :
    (fun p => Gap (P p)) ≤₀ InputGap :=
  ⟨_,h.matrices.primitive.to_comp,fun p => (gap_decode (P p)).symm⟩

theorem general_gap_hard (h : Family.Specification P) {Q : α → Prop} (hq : Coding.Pi2 Q) :
    Q ≤₀ InputGap :=
  ((family_gap_complete h).2 hq).trans (reduce_gap h)

/-- The unrestricted upper bound comes from quantifying over proposed
rankings and their integer edge tests. -/
theorem general_gap_complete (h : Family.Specification P) : Family.PiComplete InputGap :=
  ⟨DepthUpper.upper,fun hq => general_gap_hard h hq⟩

/-- Corollary 16 for the full input language and for the family of
Theorem 9, with no additional membership hypotheses. -/
theorem corollary16 (h : Family.Specification P) :
    Family.PiComplete InputGap ∧ Family.PiComplete fun p => Gap (P p) :=
  ⟨general_gap_complete h,family_gap_complete h⟩

end SLC.Consequences
