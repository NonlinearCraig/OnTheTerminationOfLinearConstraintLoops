import SLC.Source

/-!
# Finite certificates and computable enumerability

A certificate is a finite object represented by any type with a
primitive recursive coding. There is no bound on the certificate size.
Checking the pair of input and certificate must be effective. For the
converse a certificate can simply be a natural number bounding the
evaluation time of a recognizer.
-/

namespace SLC.Consequences

open Encodable
open Nat.Partrec (Code)

variable {α β : Type} [Primcodable α] [Primcodable β]
variable {P : α → Prop} {check : α × β → Prop}

/-- Soundness and completeness together, without a complexity bound. -/
def Checks (P : α → Prop) (check : α × β → Prop) : Prop :=
  ∀ x, P x ↔ ∃ w, check (x,w)

/-- The witness type can always be specialized to finite natural codes. -/
def Certifiable (P : α → Prop) : Prop :=
  ∃ test : α × ℕ → Prop, ComputablePred test ∧ Checks P test

/-- Search all codes and reject invalid decodings. This also works for
an empty or finite witness type. -/
theorem Checks.recognizable (spec : Checks P check) (hc : ComputablePred check) : REPred P := by
  obtain ⟨b,hb,rfl⟩ := ComputablePred.computable_iff.mp hc
  let test (z : α × ℕ) := ((decode (α := β) z.2).map (fun w => b (z.1,w))).getD false
  have total : Computable test :=
    ((Computable.decode.comp Computable.snd).option_map
      (hb.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂).option_getD
        (Computable.const false)
  have search : Partrec fun x : α => Nat.rfind fun n => Part.some (test (x,n)) :=
    Partrec.rfind total.to₂.partrec₂
  apply search.dom_re.of_eq
  intro x
  rw [spec]
  simp only [Nat.rfind_dom, Part.mem_some_iff, Part.some_dom, implies_true, and_true]
  constructor
  · rintro ⟨n,h⟩
    unfold test at h
    cases e : decode (α := β) n with
    | none => simp [e] at h
    | some w => exact ⟨w,by simpa [e] using h.symm⟩
  · rintro ⟨w,h⟩
    exact ⟨encode w,by simp [test,h]⟩

/-- Bounded evaluation gives a primitive recursive checker of one
natural-number certificate. -/
theorem primitive_checker (h : REPred P) :
    ∃ test : α × ℕ → Prop, PrimrecPred test ∧ Checks P test := by
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.bind_decode₂_iff.mp h)
  let check (z : α × ℕ) := (Code.evaln z.2 c (encode z.1)).isSome
  have pr : Primrec check :=
    Primrec.option_isSome.comp (Code.primrec_evaln.comp
      ((Primrec.snd.pair (Primrec.const c)).pair (Primrec.encode.comp Primrec.fst)))
  refine ⟨fun z => check z = true, Primrec.eq.comp pr (Primrec.const true), ?_⟩
  intro x
  change P x ↔ ∃ n, (Code.evaln n c (encode x)).isSome = true
  rw [← Source.halts_iff, hc]
  simp only [encodek₂,Part.coe_some,Part.bind_some]
  change P x ↔ ∃ _ : P x, True
  exact ⟨fun hx => ⟨hx,trivial⟩,fun hx => hx.choose⟩

theorem certifiable_iff : Certifiable P ↔ REPred P := by
  constructor
  · rintro ⟨_,hc,spec⟩
    exact spec.recognizable hc
  · intro h
    obtain ⟨test,pr,spec⟩ := primitive_checker h
    exact ⟨test,pr.computablePred,spec⟩

/-- Even a verifier allowed to diverge on unsuccessful certificates
can recognize only a computably enumerable set. -/
theorem Checks.recognizable_of_re (spec : Checks P check) (hc : REPred check) : REPred P := by
  obtain ⟨test,pr,ok⟩ := primitive_checker hc
  let combined (z : α × β × ℕ) := test ((z.1,z.2.1),z.2.2)
  have total : PrimrecPred combined :=
    pr.comp ((Primrec.fst.pair (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd))
  apply Checks.recognizable (check := combined) _ total.computablePred
  intro x
  rw [spec]
  constructor
  · rintro ⟨w,t⟩
    obtain ⟨n,e⟩ := (ok _).mp t
    exact ⟨(w,n),e⟩
  · rintro ⟨⟨w,n⟩,e⟩
    exact ⟨w,(ok _).mpr ⟨n,e⟩⟩

theorem no_checker (h : ¬Certifiable P) (hc : REPred check) : ¬Checks P check :=
  fun spec => h (certifiable_iff.mpr (spec.recognizable_of_re hc))

/-- A sound effective verifier for a nonenumerable set misses a true instance. -/
theorem incomplete (h : ¬Certifiable P) (hc : REPred check)
    (sound : ∀ x w, check (x,w) → P x) : ∃ x, P x ∧ ∀ w, ¬check (x,w) := by
  by_contra none
  apply no_checker h hc
  intro x
  exact ⟨fun hx => Classical.byContradiction fun hn =>
    none ⟨x,hx,fun w hw => hn ⟨w,hw⟩⟩,fun ⟨w,hw⟩ => sound x w hw⟩

end SLC.Consequences
