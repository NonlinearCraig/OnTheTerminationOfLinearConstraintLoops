import SLC.Unconditional.VerifiersPSPACEFinal5c

/-! # Unconditional `PSPACE` Verifiers: Width, Guard, Label & Cert Matrix/Poly Ops (`VerifiersPSPACEFinal5d`) -/

noncomputable section

namespace SLC.Unconditional.VerifiersB

open Matrix Polynomial Finset
open SLC.Complexity SLC.Complexity.Decision SLC.Complexity.AlgebraicOrbits
open Arith

/-! ## Section 1: Polynomial Eval, Unary Sums, and Label/Width Word Ops -/

section WidthAndLabelWordOps

theorem polyTime_unaryPolyEval (kit : PolyTimeKit) (p : Polynomial ℕ) :
    TMPolyTime (fun w => unary (p.eval w.length)) := by
  induction p using Polynomial.induction_on' with
  | add f g ihf ihg =>
    refine tmpoly_congr (fun w => ?_) (kit.append ihf ihg)
    simp only [Polynomial.eval_add, unary, List.replicate_add]
  | monomial k a =>
    have hpow : TMPolyTime (fun w => unary (w.length ^ k)) := by
      refine Nat.rec ?_ ?_ k
      · refine tmpoly_congr (fun _ => ?_) (kit.const (unary 1))
        simp
      · intro k' ihk
        refine tmpoly_congr (fun w => ?_) (polyTime_unaryMul kit ihk (kit.comp kit.unaryLen kit.id))
        rw [unaryMulWord_unary, pow_succ]
    refine tmpoly_congr (fun w => ?_) (polyTime_unaryMul kit (kit.const (unary a)) hpow)
    simp [unaryMulWord_unary]

theorem polyTime_unaryPolyEval_comp (kit : PolyTimeKit) (p : Polynomial ℕ)
    {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => unary (p.eval (f x).length)) :=
  kit.comp (polyTime_unaryPolyEval kit p) hf

private lemma isValidUnaryWord_iff_ex (w : Word) :
    (!(isValidUnaryWord w).isEmpty) = true ↔ ∃ n : ℕ, w = unary n := by
  rw [isValidUnaryWord_eq_true_iff, Option.isSome_iff_exists]
  exact exists_congr fun n => decodeUnary_eq_some_iff w n

/-- Sum of an encoded list of unary words `encodeList id (List.map unary ns)`. -/
def unaryListSumWord (wus : Word) : Word :=
  listFoldlGuarded isValidUnaryWord (fun _ => [])
    (fun p => fst p ++ sndWord p) id wus

theorem unaryListSumWord_encodeList (ns : List ℕ) :
    unaryListSumWord (encodeList unary ns) = unary ns.sum := by
  unfold unaryListSumWord
  rw [encodeList_eq_encodeList_id, listFoldlGuarded_encodeList _ _ _ _ _ _ rfl
    (fun e he => by
      simp only [List.mem_map] at he
      rcases he with ⟨k, _, rfl⟩
      exact (isValidUnaryWord_iff_ex _).mpr ⟨k, rfl⟩)]
  rw [List.foldl_map]
  suffices h : ∀ (ks : List ℕ) (acc : ℕ),
      ks.foldl (fun a k => fst (pair a (unary k)) ++ sndWord (pair a (unary k))) (unary acc) =
        unary (acc + ks.sum) by
    simpa [unary] using h ns 0
  intro ks
  induction ks with
  | nil => intro acc; simp
  | cons k ks ih =>
    intro acc
    rw [List.foldl_cons, fst_pair, sndWord_pair]
    have hadd : unary acc ++ unary k = unary (acc + k) := by
      simp [unary, ← List.replicate_add]
    rw [hadd, ih (acc + k), List.sum_cons, add_assoc]

theorem polyTime_unaryListSum (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => unaryListSumWord (f x)) := by
  obtain ⟨cF, kF, hbF⟩ := tmpoly_length_bound hf
  let B : ℕ → ℕ := fun m => _root_.Complexity.powerBound cF kF m
  have hB : TMPolyBound B := polyBound_power cF kF
  have hlen : ∀ x (ws : List Word), f x = encodeList id ws →
      (∀ e ∈ ws, (!(isValidUnaryWord e).isEmpty) = true) →
      ∀ k ≤ ws.length,
        ((ws.take k).foldl (fun a e => fst (pair a e) ++ sndWord (pair a e)) ([] : Word)).length ≤ B x.length := by
    intro x ws hfx _ k hk
    have hfn : (fun a e : Word => fst (pair a e) ++ sndWord (pair a e)) = (· ++ ·) := by
      funext a e; simp
    rw [hfn]
    have hsum_take : ∀ (l : List Word) (acc : Word),
        (l.foldl (· ++ ·) acc).length ≤ acc.length + (encodeList id l).length := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons e l ihl =>
        intro acc
        rw [List.foldl_cons]
        have := ihl (acc ++ e)
        simp only [List.length_append, encodeList_cons, length_pair, id_eq] at this ⊢
        omega
    have htake_len : (encodeList id (ws.take k)).length ≤ (encodeList id ws).length := by
      clear * -
      induction ws generalizing k with
      | nil => simp
      | cons a ws ihw =>
        cases k with
        | zero => simp
        | succ k =>
          simp only [List.take_succ_cons, encodeList_cons, length_pair]
          have := ihw k
          omega
    calc ((ws.take k).foldl (· ++ ·) ([] : Word)).length
        ≤ ([] : Word).length + (encodeList id (ws.take k)).length := hsum_take (ws.take k) []
      _ ≤ (encodeList id ws).length := by simpa using htake_len
      _ = (f x).length := by rw [hfx]
      _ ≤ B x.length := hbF x
  have hstep := kit.append kit.fst kit.snd
  refine tmpoly_congr (fun x => by unfold unaryListSumWord; rfl)
    (polyTime_listFoldlGuarded kit (polyTime_isValidUnary kit kit.id)
      (kit.const []) hstep hf hB hlen)

private lemma length_tail_encodeInt (z : ℤ) :
    (encodeInt z).tail.length = z.natAbs.log2 + 1 := by
  have hlen := Decision.length_encodeInt z
  have hcons : ∃ b tl, encodeInt z = b :: tl := by
    unfold Decision.encodeInt; exact ⟨_, _, rfl⟩
  rcases hcons with ⟨b, tl, h⟩
  rw [h, List.length_cons] at hlen
  rw [h, List.tail_cons]
  omega

/-- Unary `z.natAbs.log2 + 1` from `encodeInt z`. -/
def intBitLenUnaryWord (w : Word) : Word :=
  unary w.tail.length

theorem intBitLenUnaryWord_encodeInt (z : ℤ) :
    intBitLenUnaryWord (encodeInt z) = unary (z.natAbs.log2 + 1) := by
  unfold intBitLenUnaryWord
  rw [length_tail_encodeInt]

theorem polyTime_intBitLenUnary (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => intBitLenUnaryWord (f x)) := by
  have h1 : TMPolyTime (fun w => unary (List.tail w).length) := kit.comp kit.unaryLen kit.tail
  exact tmpoly_congr (fun x => rfl) (kit.comp h1 hf)

/-- Compute `unary (Labels.inputBits P)` from `wp = encodePackedRows ⟨n, r, P⟩`. -/
def inputBitsWord (wp : Word) : Word :=
  let wn := fst3 wp
  let wr := snd3 wp
  let wrows := thd3 wp
  unaryListSumWord (ofFnUnaryWithWord (fun s =>
    let row := listGetWord (sndWord s) (sndWord (fst s))
    let wn' := fst (fst s)
    let wb := intBitLenUnaryWord (fst3 row)
    let wAsum := unaryListSumWord (ofFnUnaryWithWord (fun t =>
      intBitLenUnaryWord (listGetWord (sndWord t) (fst t))) wn' (snd3 row))
    let wBsum := unaryListSumWord (ofFnUnaryWithWord (fun t =>
      intBitLenUnaryWord (listGetWord (sndWord t) (fst t))) wn' (thd3 row))
    wb ++ wAsum ++ wBsum) wr (pair wn wrows))

theorem inputBitsWord_encodePackedRows {n r : ℕ} (P : Rows n r) :
    inputBitsWord (Decision.encodePackedRows ⟨n, r, P⟩) = unary (Labels.inputBits P) := by
  have hn_eq : fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n := by simp [Decision.encodePackedRows]
  have hr_eq : snd3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary r := by simp [Decision.encodePackedRows]
  have hrows_eq : thd3 (Decision.encodePackedRows ⟨n, r, P⟩) =
      encodeList id (List.ofFn fun i : Fin r => Decision.encodeRow n (P.A i) (P.B i) (P.rhs i)) := by
    simp [Decision.encodePackedRows, encodeList_eq_encodeList_id, List.map_ofFn]; rfl
  unfold inputBitsWord
  dsimp only
  rw [hn_eq, hr_eq, hrows_eq, ofFnUnaryWithWord_eq]
  have hlist : encodeList id ((List.finRange r).map (fun i : Fin r =>
      let row := listGetWord (sndWord (pair (pair (unary n) (encodeList id (List.ofFn fun j : Fin r =>
        Decision.encodeRow n (P.A j) (P.B j) (P.rhs j)))) (unary i.val)))
        (sndWord (fst (pair (pair (unary n) (encodeList id (List.ofFn fun j : Fin r =>
          Decision.encodeRow n (P.A j) (P.B j) (P.rhs j)))) (unary i.val))))
      let wn' := fst (fst (pair (pair (unary n) (encodeList id (List.ofFn fun j : Fin r =>
        Decision.encodeRow n (P.A j) (P.B j) (P.rhs j)))) (unary i.val)))
      let wb := intBitLenUnaryWord (fst3 row)
      let wAsum := unaryListSumWord (ofFnUnaryWithWord (fun t =>
        intBitLenUnaryWord (listGetWord (sndWord t) (fst t))) wn' (snd3 row))
      let wBsum := unaryListSumWord (ofFnUnaryWithWord (fun t =>
        intBitLenUnaryWord (listGetWord (sndWord t) (fst t))) wn' (thd3 row))
      wb ++ wAsum ++ wBsum)) =
      encodeList unary (List.ofFn fun i : Fin r =>
        ((P.rhs i).natAbs.log2 + 1) +
        (∑ j : Fin n, ((P.A i j).natAbs.log2 + 1)) +
        (∑ j : Fin n, ((P.B i j).natAbs.log2 + 1))) := by
    conv_rhs => rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro i _
    simp only [fst_pair, sndWord_pair, Function.comp_apply]
    rw [listGetWord_encodeList i.val _ (by simp [i.isLt]), List.getElem_ofFn]
    have hrowA : snd3 (Decision.encodeRow n (P.A i) (P.B i) (P.rhs i)) =
        encodeList id (List.ofFn fun j : Fin n => encodeInt (P.A i j)) := by
      simp [Decision.encodeRow, encodeList_eq_encodeList_id, List.map_ofFn]; rfl
    have hrowB : thd3 (Decision.encodeRow n (P.A i) (P.B i) (P.rhs i)) =
        encodeList id (List.ofFn fun j : Fin n => encodeInt (P.B i j)) := by
      simp [Decision.encodeRow, encodeList_eq_encodeList_id, List.map_ofFn]; rfl
    have hrowC : fst3 (Decision.encodeRow n (P.A i) (P.B i) (P.rhs i)) = encodeInt (P.rhs i) := by
      simp [Decision.encodeRow]
    have hsumVec : ∀ v : Fin n → ℤ,
        unaryListSumWord (ofFnUnaryWithWord (fun t => intBitLenUnaryWord (listGetWord (sndWord t) (fst t)))
          (unary n) (encodeList id (List.ofFn fun j : Fin n => encodeInt (v j)))) =
          unary (∑ j : Fin n, ((v j).natAbs.log2 + 1)) := fun v => by
      rw [ofFnUnaryWithWord_eq]
      have hl : encodeList id ((List.finRange n).map fun j : Fin n =>
          intBitLenUnaryWord (listGetWord (sndWord (pair (encodeList id (List.ofFn fun k : Fin n => encodeInt (v k))) (unary j.val)))
            (fst (pair (encodeList id (List.ofFn fun k : Fin n => encodeInt (v k))) (unary j.val))))) =
          encodeList unary (List.ofFn fun j : Fin n => (v j).natAbs.log2 + 1) := by
        conv_rhs => rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
        apply congrArg (encodeList id)
        apply List.map_congr_left
        intro j _
        simp only [fst_pair, sndWord_pair, Function.comp_apply]
        rw [listGetWord_encodeList j.val _ (by simp [j.isLt]), List.getElem_ofFn,
          intBitLenUnaryWord_encodeInt]
      rw [hl, unaryListSumWord_encodeList, List.sum_ofFn]
    rw [hrowC, hrowA, hrowB, intBitLenUnaryWord_encodeInt, hsumVec (P.A i), hsumVec (P.B i)]
    simp only [unary, ← List.replicate_add]
  rw [hlist, unaryListSumWord_encodeList, List.sum_ofFn]
  unfold Labels.inputBits Labels.labelBits
  simp only [Finset.sum_add_distrib, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]

theorem polyTime_inputBits (kit : PolyTimeKit) {fp : Word → Word} (hp : TMPolyTime fp) :
    TMPolyTime (fun x => inputBitsWord (fp x)) := by
  have hTail : TMPolyTime (fun t => intBitLenUnaryWord (listGetWord (sndWord t) (fst t))) :=
    polyTime_intBitLenUnary kit (polyTime_listGet kit kit.snd kit.fst)
  have hElem : TMPolyTime (fun s =>
      let row := listGetWord (sndWord s) (sndWord (fst s))
      let wn' := fst (fst s)
      let wb := intBitLenUnaryWord (fst3 row)
      let wAsum := unaryListSumWord (ofFnUnaryWithWord (fun t =>
        intBitLenUnaryWord (listGetWord (sndWord t) (fst t))) wn' (snd3 row))
      let wBsum := unaryListSumWord (ofFnUnaryWithWord (fun t =>
        intBitLenUnaryWord (listGetWord (sndWord t) (fst t))) wn' (thd3 row))
      wb ++ wAsum ++ wBsum) := by
    have hrow := polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst)
    have hwn' := kit.comp kit.fst kit.fst
    have hwb := polyTime_intBitLenUnary kit (polyTime_fst3 kit hrow)
    have hwA := polyTime_unaryListSum kit (polyTime_ofFnUnaryWith2 kit hTail hwn' (polyTime_snd3 kit hrow))
    have hwB := polyTime_unaryListSum kit (polyTime_ofFnUnaryWith2 kit hTail hwn' (polyTime_thd3 kit hrow))
    exact kit.append (kit.append hwb hwA) hwB
  exact polyTime_unaryListSum kit (polyTime_ofFnUnaryWith2 kit hElem (polyTime_snd3 kit hp)
    (kit.pair_fun (polyTime_fst3 kit hp) (polyTime_thd3 kit hp)))

/-- Unary `IntegerHull.Box.rayExponent n b = (1 + (4 * n + 1) + b) * (4 * n + 1)`. -/
def rayExpWord (wn wb : Word) : Word :=
  let w4n1 := true :: (wn ++ wn ++ wn ++ wn)
  unaryMulWord (true :: (w4n1 ++ wb)) w4n1

private lemma unary_add_u (a b : ℕ) : unary a ++ unary b = unary (a + b) := by
  simp [unary, ← List.replicate_add]

theorem rayExpWord_unary (n b : ℕ) :
    rayExpWord (unary n) (unary b) = unary (IntegerHull.Box.rayExponent n b) := by
  unfold rayExpWord IntegerHull.Box.rayExponent
  dsimp only
  rw [unary_add_u, unary_add_u, unary_add_u,
    show true :: unary (n + n + n + n) = unary (n + n + n + n + 1) from rfl,
    show n + n + n + n + 1 = 4 * n + 1 by omega,
    unary_add_u,
    show true :: unary (4 * n + 1 + b) = unary (4 * n + 1 + b + 1) from rfl,
    show 4 * n + 1 + b + 1 = 1 + (4 * n + 1) + b by omega,
    unaryMulWord_unary]

theorem polyTime_rayExp (kit : PolyTimeKit) {fn fb : Word → Word}
    (hn : TMPolyTime fn) (hb : TMPolyTime fb) :
    TMPolyTime (fun x => rayExpWord (fn x) (fb x)) := by
  have hw4n1 := kit.comp (kit.cons true) (kit.append (kit.append (kit.append hn hn) hn) hn)
  exact polyTime_unaryMul kit (kit.comp (kit.cons true) (kit.append hw4n1 hb)) hw4n1

/-- Unary `IntegerHull.Box.edgeBits n b ρ = (4 * n + 1) + ρ + rayExponent n b`. -/
def edgeBitsWord (wn wb wrho : Word) : Word :=
  (true :: (wn ++ wn ++ wn ++ wn)) ++ wrho ++ rayExpWord wn wb

theorem edgeBitsWord_unary (n b ρ : ℕ) :
    edgeBitsWord (unary n) (unary b) (unary ρ) = unary (IntegerHull.Box.edgeBits n b ρ) := by
  unfold edgeBitsWord IntegerHull.Box.edgeBits
  rw [rayExpWord_unary, unary_add_u, unary_add_u, unary_add_u,
    show true :: unary (n + n + n + n) = unary (n + n + n + n + 1) from rfl,
    show n + n + n + n + 1 = 4 * n + 1 by omega,
    unary_add_u, unary_add_u]

theorem polyTime_edgeBits (kit : PolyTimeKit) {fn fb frho : Word → Word}
    (hn : TMPolyTime fn) (hb : TMPolyTime fb) (hrho : TMPolyTime frho) :
    TMPolyTime (fun x => edgeBitsWord (fn x) (fb x) (frho x)) :=
  kit.append (kit.append (kit.comp (kit.cons true) (kit.append (kit.append (kit.append hn hn) hn) hn)) hrho)
    (polyTime_rayExp kit hn hb)

/-- Unary `Branching.Short.bits n b = edgeBits n b ((b + 2) * (n + 1) + 1)`. -/
def shortBitsWord (wn wb : Word) : Word :=
  edgeBitsWord wn wb (true :: unaryMulWord (true :: true :: wb) (true :: wn))

theorem shortBitsWord_unary (n b : ℕ) :
    shortBitsWord (unary n) (unary b) = unary (SLC.Branching.Short.bits n b) := by
  unfold shortBitsWord SLC.Branching.Short.bits SLC.Branching.Short.widths
  have hb2 : true :: true :: unary b = unary (b + 2) := rfl
  have hn1 : true :: unary n = unary (n + 1) := rfl
  rw [hb2, hn1, unaryMulWord_unary]
  exact edgeBitsWord_unary n b ((b + 2) * (n + 1) + 1)

theorem polyTime_shortBits (kit : PolyTimeKit) {fn fb : Word → Word}
    (hn : TMPolyTime fn) (hb : TMPolyTime fb) :
    TMPolyTime (fun x => shortBitsWord (fn x) (fb x)) :=
  polyTime_edgeBits kit hn hb
    (kit.comp (kit.cons true) (polyTime_unaryMul kit
      (kit.comp (kit.cons true) (kit.comp (kit.cons true) hb)) (kit.comp (kit.cons true) hn)))

/-- Unary `Labels.matrixWidth P`. -/
def matrixWidthWord (wp : Word) : Word :=
  let wn := fst3 wp
  shortBitsWord wn (rayExpWord wn (inputBitsWord wp))

theorem matrixWidthWord_encodePackedRows {n r : ℕ} (P : Rows n r) :
    matrixWidthWord (Decision.encodePackedRows ⟨n, r, P⟩) = unary (Labels.matrixWidth P) := by
  unfold matrixWidthWord Labels.matrixWidth Labels.matrixBits
  dsimp only
  rw [show fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n by simp [Decision.encodePackedRows],
    inputBitsWord_encodePackedRows, rayExpWord_unary, shortBitsWord_unary]

theorem polyTime_matrixWidth (kit : PolyTimeKit) {fp : Word → Word} (hp : TMPolyTime fp) :
    TMPolyTime (fun x => matrixWidthWord (fp x)) :=
  polyTime_shortBits kit (polyTime_fst3 kit hp) (polyTime_rayExp kit (polyTime_fst3 kit hp) (polyTime_inputBits kit hp))

/-- Unary `Labels.growth n b m = 2 * n + b + m + 2`. -/
def growthWord (wn wb wm : Word) : Word :=
  wn ++ wn ++ wb ++ wm ++ [true, true]

theorem growthWord_unary (n b m : ℕ) :
    growthWord (unary n) (unary b) (unary m) = unary (Labels.growth n b m) := by
  unfold growthWord Labels.growth
  rw [unary_add_u, unary_add_u, unary_add_u, show ([true, true] : Word) = unary 2 from rfl, unary_add_u]
  congr 1; ring

theorem polyTime_growth (kit : PolyTimeKit) {fn fb fm : Word → Word}
    (hn : TMPolyTime fn) (hb : TMPolyTime fb) (hm : TMPolyTime fm) :
    TMPolyTime (fun x => growthWord (fn x) (fb x) (fm x)) :=
  kit.append (kit.append (kit.append (kit.append hn hn) hb) hm) (kit.const [true, true])

/-- Unary `Labels.tightWidth n (inputBits P) (matrixWidth P)`. -/
def tightWidthWord (wp : Word) : Word :=
  let wn := fst3 wp
  shortBitsWord wn (growthWord wn (inputBitsWord wp) (matrixWidthWord wp))

theorem tightWidthWord_encodePackedRows {n r : ℕ} (P : Rows n r) :
    tightWidthWord (Decision.encodePackedRows ⟨n, r, P⟩) =
      unary (Labels.tightWidth n (Labels.inputBits P) (Labels.matrixWidth P)) := by
  unfold tightWidthWord Labels.tightWidth
  dsimp only
  rw [show fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n by simp [Decision.encodePackedRows],
    inputBitsWord_encodePackedRows, matrixWidthWord_encodePackedRows, growthWord_unary, shortBitsWord_unary]

theorem polyTime_tightWidth (kit : PolyTimeKit) {fp : Word → Word} (hp : TMPolyTime fp) :
    TMPolyTime (fun x => tightWidthWord (fp x)) :=
  polyTime_shortBits kit (polyTime_fst3 kit hp)
    (polyTime_growth kit (polyTime_fst3 kit hp) (polyTime_inputBits kit hp) (polyTime_matrixWidth kit hp))

/-- Unary `Labels.boxWidth P`. -/
def boxWidthWord (wp : Word) : Word :=
  let wn := fst3 wp
  let wr := snd3 wp
  let wb := inputBitsWord wp
  let wg := growthWord wn wb (matrixWidthWord wp)
  edgeBitsWord wn wb wr ++ unaryMulWord (true :: wn) (true :: (wg ++ wg))

theorem boxWidthWord_encodePackedRows {n r : ℕ} (P : Rows n r) :
    boxWidthWord (Decision.encodePackedRows ⟨n, r, P⟩) = unary (Labels.boxWidth P) := by
  unfold boxWidthWord Labels.boxWidth Labels.radiusBits Labels.width
  dsimp only
  rw [show fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n by simp [Decision.encodePackedRows],
    show snd3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary r by simp [Decision.encodePackedRows],
    inputBitsWord_encodePackedRows, matrixWidthWord_encodePackedRows, growthWord_unary, unary_add_u]
  have h2g1 : true :: unary (Labels.growth n (Labels.inputBits P) (Labels.matrixWidth P) +
      Labels.growth n (Labels.inputBits P) (Labels.matrixWidth P)) =
      unary (2 * Labels.growth n (Labels.inputBits P) (Labels.matrixWidth P) + 1) := by
    rw [show true :: unary (Labels.growth n (Labels.inputBits P) (Labels.matrixWidth P) +
        Labels.growth n (Labels.inputBits P) (Labels.matrixWidth P)) =
      unary (Labels.growth n (Labels.inputBits P) (Labels.matrixWidth P) +
        Labels.growth n (Labels.inputBits P) (Labels.matrixWidth P) + 1) from rfl]
    congr 1; omega
  rw [h2g1, show true :: unary n = unary (n + 1) from rfl, unaryMulWord_unary,
    edgeBitsWord_unary, unary_add_u]

theorem polyTime_boxWidth (kit : PolyTimeKit) {fp : Word → Word} (hp : TMPolyTime fp) :
    TMPolyTime (fun x => boxWidthWord (fp x)) := by
  have hwn := polyTime_fst3 kit hp
  have hwr := polyTime_snd3 kit hp
  have hwb := polyTime_inputBits kit hp
  have hwg := polyTime_growth kit hwn hwb (polyTime_matrixWidth kit hp)
  exact kit.append (polyTime_edgeBits kit hwn hwb hwr)
    (polyTime_unaryMul kit (kit.comp (kit.cons true) hwn)
      (kit.comp (kit.cons true) (kit.append hwg hwg)))

/-- Unary `Labels.labelBits a` on `wn = unary n`, `wr = unary r`, `wa = encodeFinMatrix encodeInt a`. -/
def labelBitsWord (wn wr wa : Word) : Word :=
  unaryListSumWord (ofFnUnaryWithWord (fun s =>
    let row := listGetWord (sndWord s) (sndWord (fst s))
    unaryListSumWord (ofFnUnaryWithWord (fun t =>
      intBitLenUnaryWord (listGetWord (sndWord t) (fst t))) (fst (fst s)) row))
    wn (pair wr wa))

theorem labelBitsWord_encodeFinMatrix {n r : ℕ} (a : Labels.Label n r) :
    labelBitsWord (unary n) (unary r) (encodeFinMatrix encodeInt a) = unary (Labels.labelBits a) := by
  unfold labelBitsWord
  rw [ofFnUnaryWithWord_eq]
  have hlist : encodeList id ((List.finRange n).map fun j : Fin n =>
      let row := listGetWord (sndWord (pair (pair (unary r) (encodeFinMatrix encodeInt a)) (unary j.val)))
        (sndWord (fst (pair (pair (unary r) (encodeFinMatrix encodeInt a)) (unary j.val))))
      unaryListSumWord (ofFnUnaryWithWord (fun t =>
        intBitLenUnaryWord (listGetWord (sndWord t) (fst t))) (fst (fst (pair (pair (unary r) (encodeFinMatrix encodeInt a)) (unary j.val)))) row)) =
      encodeList unary (List.ofFn fun j : Fin n => ∑ i : Fin r, ((a j i).natAbs.log2 + 1)) := by
    conv_rhs => rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro j _
    simp only [fst_pair, sndWord_pair, Function.comp_apply]
    have hrow : listGetWord (unary j.val) (encodeFinMatrix encodeInt a) =
        encodeList id (List.ofFn fun i : Fin r => encodeInt (a j i)) := by
      unfold encodeFinMatrix
      rw [encodeList_eq_encodeList_id, listGetWord_encodeList j.val _ (by simp [j.isLt]),
        List.getElem_map, List.getElem_ofFn, encodeList_eq_encodeList_id, List.map_ofFn]
      rfl
    rw [hrow, ofFnUnaryWithWord_eq]
    have hl : encodeList id ((List.finRange r).map fun i : Fin r =>
        intBitLenUnaryWord (listGetWord (sndWord (pair (encodeList id (List.ofFn fun k : Fin r => encodeInt (a j k))) (unary i.val)))
          (fst (pair (encodeList id (List.ofFn fun k : Fin r => encodeInt (a j k))) (unary i.val))))) =
        encodeList unary (List.ofFn fun i : Fin r => (a j i).natAbs.log2 + 1) := by
      conv_rhs => rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
      apply congrArg (encodeList id)
      apply List.map_congr_left
      intro i _
      simp only [fst_pair, sndWord_pair, Function.comp_apply]
      rw [listGetWord_encodeList i.val _ (by simp [i.isLt]), List.getElem_ofFn,
        intBitLenUnaryWord_encodeInt]
    rw [hl, unaryListSumWord_encodeList, List.sum_ofFn]
  rw [hlist, unaryListSumWord_encodeList, List.sum_ofFn]
  rfl

theorem polyTime_labelBits (kit : PolyTimeKit) {fn fr fa : Word → Word}
    (hn : TMPolyTime fn) (hr : TMPolyTime fr) (ha : TMPolyTime fa) :
    TMPolyTime (fun x => labelBitsWord (fn x) (fr x) (fa x)) := by
  have hTail : TMPolyTime (fun t => intBitLenUnaryWord (listGetWord (sndWord t) (fst t))) :=
    polyTime_intBitLenUnary kit (polyTime_listGet kit kit.snd kit.fst)
  have hRow := polyTime_unaryListSum kit (polyTime_ofFnUnaryWith2 kit hTail
    (kit.comp kit.fst kit.fst) (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst)))
  exact polyTime_unaryListSum kit (polyTime_ofFnUnaryWith2 kit hRow hn (kit.pair_fun hr ha))

/-- Unary `Labels.sizeBound n r (inputBits P) (matrixWidth P) (labelBits a)`. -/
def sizeBoundWord (wp wa : Word) : Word :=
  let wn := fst3 wp
  let wr := snd3 wp
  let wb := inputBitsWord wp
  let wm := matrixWidthWord wp
  let ws := labelBitsWord wn wr wa
  let wmag := wb ++ ws ++ unaryMulWord wn (wm ++ wn) ++ growthWord wn wb wm
  let wrho := wr ++ unaryMulWord wn (wr ++ wr)
  edgeBitsWord wn wmag wrho

theorem sizeBoundWord_encodePackedRows {n r : ℕ} (P : Rows n r) (a : Labels.Label n r) :
    sizeBoundWord (Decision.encodePackedRows ⟨n, r, P⟩) (encodeFinMatrix encodeInt a) =
      unary (Labels.sizeBound n r (Labels.inputBits P) (Labels.matrixWidth P) (Labels.labelBits a)) := by
  unfold sizeBoundWord Labels.sizeBound Labels.magnitude
  dsimp only
  rw [show fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n by simp [Decision.encodePackedRows],
    show snd3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary r by simp [Decision.encodePackedRows],
    inputBitsWord_encodePackedRows, matrixWidthWord_encodePackedRows,
    labelBitsWord_encodeFinMatrix, growthWord_unary]
  have hwmn : unary (Labels.matrixWidth P) ++ unary n = unary (Labels.matrixWidth P + n) := unary_add_u _ _
  have hwr2 : unary r ++ unary r = unary (r * 2) := by rw [unary_add_u]; congr 1; omega
  rw [hwmn, hwr2, unaryMulWord_unary, unaryMulWord_unary]
  have hmag : unary (Labels.inputBits P) ++ unary (Labels.labelBits a) ++
      unary (n * (Labels.matrixWidth P + n)) ++
      unary (Labels.growth n (Labels.inputBits P) (Labels.matrixWidth P)) =
      unary (Labels.inputBits P + Labels.labelBits a + n * (Labels.matrixWidth P + n) +
        Labels.growth n (Labels.inputBits P) (Labels.matrixWidth P)) := by
    simp only [unary_add_u]
  have hrho : unary r ++ unary (n * (r * 2)) = unary (r + n * (r * 2)) := unary_add_u _ _
  rw [hmag, hrho, edgeBitsWord_unary]

theorem polyTime_sizeBound (kit : PolyTimeKit) {fp fa : Word → Word}
    (hp : TMPolyTime fp) (ha : TMPolyTime fa) :
    TMPolyTime (fun x => sizeBoundWord (fp x) (fa x)) := by
  have hwn := polyTime_fst3 kit hp
  have hwr := polyTime_snd3 kit hp
  have hwb := polyTime_inputBits kit hp
  have hwm := polyTime_matrixWidth kit hp
  have hws := polyTime_labelBits kit hwn hwr ha
  have hwmag := kit.append (kit.append (kit.append hwb hws) (polyTime_unaryMul kit hwn (kit.append hwm hwn)))
    (polyTime_growth kit hwn hwb hwm)
  have hrho := kit.append hwr (polyTime_unaryMul kit hwn (kit.append hwr hwr))
  exact polyTime_edgeBits kit hwn hwmag hrho

lemma labels_power_matHom_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : ℕ) (x : Vec n) :
    Labels.power (matHom M) j x = (M ^ j) *ᵥ x := by
  induction j generalizing x with
  | zero => simp [Labels.power]
  | succ j ih =>
    rw [Labels.power_succ, ih, show (matHom M) x = M *ᵥ x from rfl, Matrix.mulVec_mulVec, ← pow_succ]

lemma labels_J_matHom_eq {n r : ℕ} (P : Rows n r) (M : Matrix (Fin n) (Fin n) ℤ)
    (i : Fin r) (x : Vec n) :
    Labels.J P (matHom M) i x = ∑ k : Fin n, certGuardRow P M i k * x k := by
  rw [Labels.J_apply, Rows.lhs_eq]
  change (∑ k, P.A i k * x k) + ∑ l, P.B i l * (∑ k, M l k * x k) =
    ∑ k, (P.A i k + ∑ l, P.B i l * M l k) * x k
  simp_rw [Finset.mul_sum, add_mul]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [← mul_assoc, ← Finset.sum_mul]

/-- Compute `encodeFinMatrix encodeInt (certGuardRow P M_mat)` (`wp = encodePackedRows ⟨n, r, P⟩`,
`wM = encodeFinMatrix encodeInt M_mat`). -/
def certGuardMatWord (wp wM : Word) : Word :=
  let wn := fst3 wp
  let wr := snd3 wp
  let wrows := thd3 wp
  ofFnUnaryWithWord (fun s =>
    let row := listGetWord (sndWord s) (fst (sndWord (fst s)))
    let wn' := fst (fst s)
    let wM' := sndWord (sndWord (fst s))
    let wA := snd3 row
    let wB := thd3 row
    ofFnUnaryWithWord (fun t =>
      let wk := sndWord t
      let wn'' := fst (fst t)
      let wA' := fst (sndWord (fst t))
      let wB' := fst (sndWord (sndWord (fst t)))
      let wM'' := sndWord (sndWord (sndWord (fst t)))
      let wcol := ofFnUnaryWithWord (fun u =>
        listGetWord (fst (fst u)) (listGetWord (sndWord u) (sndWord (fst u)))) wn'' (pair wk wM'')
      intAddWord (listGetWord wk wA') (intDotWord wn'' wB' wcol))
      wn' (pair wn' (pair wA (pair wB wM'))))
    wr (pair wn (pair wrows wM))

theorem certGuardMatWord_encode {n r : ℕ} (P : Rows n r) (M_mat : Matrix (Fin n) (Fin n) ℤ) :
    certGuardMatWord (Decision.encodePackedRows ⟨n, r, P⟩) (encodeFinMatrix encodeInt M_mat) =
      encodeFinMatrix encodeInt (Matrix.of (certGuardRow P M_mat)) := by
  have hn_eq : fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n := by simp [Decision.encodePackedRows]
  have hr_eq : snd3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary r := by simp [Decision.encodePackedRows]
  have hrows_eq : thd3 (Decision.encodePackedRows ⟨n, r, P⟩) =
      encodeList id (List.ofFn fun i : Fin r => Decision.encodeRow n (P.A i) (P.B i) (P.rhs i)) := by
    simp [Decision.encodePackedRows, encodeList_eq_encodeList_id, List.map_ofFn]; rfl
  unfold certGuardMatWord
  dsimp only
  rw [hn_eq, hr_eq, hrows_eq, ofFnUnaryWithWord_eq]
  conv_rhs => unfold encodeFinMatrix; rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
  apply congrArg (encodeList id)
  apply List.map_congr_left
  intro i _
  simp only [fst_pair, sndWord_pair]
  rw [listGetWord_encodeList i.val _ (by simp [i.isLt]), List.getElem_ofFn, ofFnUnaryWithWord_eq]
  have hrowA : snd3 (Decision.encodeRow n (P.A i) (P.B i) (P.rhs i)) = encodeFinVec encodeInt (P.A i) := by
    simp [Decision.encodeRow, encodeFinVec]
  have hrowB : thd3 (Decision.encodeRow n (P.A i) (P.B i) (P.rhs i)) = encodeFinVec encodeInt (P.B i) := by
    simp [Decision.encodeRow, encodeFinVec]
  rw [hrowA, hrowB]
  change encodeList id _ = encodeList encodeInt (List.ofFn (certGuardRow P M_mat i))
  conv_rhs => rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
  apply congrArg (encodeList id)
  apply List.map_congr_left
  intro k _
  simp only [fst_pair, sndWord_pair]
  have hcol : ofFnUnaryWithWord (fun u =>
      listGetWord (fst (fst u)) (listGetWord (sndWord u) (sndWord (fst u)))) (unary n)
      (pair (unary k.val) (encodeFinMatrix encodeInt M_mat)) =
      encodeFinVec encodeInt (fun l => M_mat l k) := by
    rw [ofFnUnaryWithWord_eq]
    conv_rhs => unfold encodeFinVec; rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro l _
    simp only [fst_pair, sndWord_pair, Function.comp_apply]
    unfold encodeFinMatrix
    rw [encodeList_eq_encodeList_id, listGetWord_encodeList l.val _ (by simp [l.isLt]),
      List.getElem_map, List.getElem_ofFn,
      encodeList_eq_encodeList_id, listGetWord_encodeList k.val _ (by simp [k.isLt]),
      List.getElem_map, List.getElem_ofFn]
  have hAk : listGetWord (unary k.val) (encodeFinVec encodeInt (P.A i)) = encodeInt (P.A i k) := by
    unfold encodeFinVec
    rw [encodeList_eq_encodeList_id, listGetWord_encodeList k.val _ (by simp [k.isLt]),
      List.getElem_map, List.getElem_ofFn]
  rw [hcol, hAk, intDotWord_encodeFinVec, intAddWord_encodeInt]
  rfl

theorem polyTime_certGuardMat (kit : PolyTimeKit) {fp fM : Word → Word}
    (hp : TMPolyTime fp) (hM : TMPolyTime fM) :
    TMPolyTime (fun x => certGuardMatWord (fp x) (fM x)) := by
  have hColElem := polyTime_listGet kit (kit.comp kit.fst kit.fst)
    (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst))
  have hCol := polyTime_ofFnUnaryWith2 kit hColElem (kit.comp kit.fst kit.fst)
    (kit.pair_fun kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd kit.fst))))
  have hEntry := polyTime_intAdd kit
    (polyTime_listGet kit kit.snd (kit.comp kit.fst (kit.comp kit.snd kit.fst)))
    (polyTime_intDot kit (kit.comp kit.fst kit.fst)
      (kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd kit.fst))) hCol)
  have hRowFn : TMPolyTime (fun s =>
      let row := listGetWord (sndWord s) (fst (sndWord (fst s)))
      let wn' := fst (fst s)
      let wM' := sndWord (sndWord (fst s))
      let wA := snd3 row
      let wB := thd3 row
      ofFnUnaryWithWord (fun t =>
        let wk := sndWord t
        let wn'' := fst (fst t)
        let wA' := fst (sndWord (fst t))
        let wB' := fst (sndWord (sndWord (fst t)))
        let wM'' := sndWord (sndWord (sndWord (fst t)))
        let wcol := ofFnUnaryWithWord (fun u =>
          listGetWord (fst (fst u)) (listGetWord (sndWord u) (sndWord (fst u)))) wn'' (pair wk wM'')
        intAddWord (listGetWord wk wA') (intDotWord wn'' wB' wcol))
        wn' (pair wn' (pair wA (pair wB wM')))) := by
    have hrow := polyTime_listGet kit kit.snd (kit.comp kit.fst (kit.comp kit.snd kit.fst))
    exact polyTime_ofFnUnaryWith2 kit hEntry (kit.comp kit.fst kit.fst)
      (kit.pair_fun (kit.comp kit.fst kit.fst)
        (kit.pair_fun (polyTime_snd3 kit hrow)
          (kit.pair_fun (polyTime_thd3 kit hrow) (kit.comp kit.snd (kit.comp kit.snd kit.fst)))))
  exact polyTime_ofFnUnaryWith2 kit hRowFn (polyTime_snd3 kit hp)
    (kit.pair_fun (polyTime_fst3 kit hp) (kit.pair_fun (polyTime_thd3 kit hp) hM))

/-- `Labels.J P (matHom M_mat) j x` on `wn = unary n`, `wG = encodeFinMatrix encodeInt (certGuardRow P M_mat)`,
`wj = unary j`, `wx = encodeFinVec encodeInt x`. -/
def labelsJWord (wn wG wj wx : Word) : Word :=
  intDotWord wn (listGetWord wj wG) wx

theorem labelsJWord_spec {n r : ℕ} (P : Rows n r) (M_mat : Matrix (Fin n) (Fin n) ℤ)
    (j : Fin r) (x : Vec n) :
    labelsJWord (unary n) (encodeFinMatrix encodeInt (certGuardRow P M_mat))
        (unary j.val) (encodeFinVec encodeInt x) =
      encodeInt (Labels.J P (matHom M_mat) j x) := by
  unfold labelsJWord
  have hrow : listGetWord (unary j.val) (encodeFinMatrix encodeInt (certGuardRow P M_mat)) =
      encodeFinVec encodeInt (certGuardRow P M_mat j) := by
    unfold encodeFinMatrix encodeFinVec
    rw [encodeList_eq_encodeList_id, listGetWord_encodeList j.val _ (by simp [j.isLt]),
      List.getElem_map, List.getElem_ofFn]
  rw [hrow, intDotWord_encodeFinVec, ← labels_J_matHom_eq P M_mat j x]

theorem polyTime_labelsJ (kit : PolyTimeKit) {fn fG fj fx : Word → Word}
    (hn : TMPolyTime fn) (hG : TMPolyTime fG) (hj : TMPolyTime fj) (hx : TMPolyTime fx) :
    TMPolyTime (fun w => labelsJWord (fn w) (fG w) (fj w) (fx w)) :=
  polyTime_intDot kit hn (polyTime_listGet kit hj hG) hx

/-- `Labels.Cone P (matHom M_mat) x`. -/
def labelsConeWord (wn wr wG wx : Word) : Word :=
  allTrueUnaryWord (fun s =>
    let wj := sndWord s
    let wn' := fst (fst s)
    let wG' := fst (sndWord (fst s))
    let wx' := sndWord (sndWord (fst s))
    if (intLtWord (labelsJWord wn' wG' wj wx') (encodeInt 0)).isEmpty then [true] else [])
    wr (pair wn (pair wG wx))

theorem labelsConeWord_spec {n r : ℕ} (P : Rows n r) (M_mat : Matrix (Fin n) (Fin n) ℤ) (x : Vec n) :
    (!(labelsConeWord (unary n) (unary r) (encodeFinMatrix encodeInt (certGuardRow P M_mat))
        (encodeFinVec encodeInt x)).isEmpty) = true ↔
      Labels.Cone P (matHom M_mat) x := by
  unfold labelsConeWord Labels.Cone
  rw [allTrueUnaryWord_spec]
  refine forall_congr' fun j => ?_
  simp only [fst_pair, sndWord_pair, labelsJWord_spec, intLtWord_encodeInt, not_isEmpty_ite_bool]
  by_cases hj : 0 ≤ Labels.J P (matHom M_mat) j x
  · simp [hj, Int.not_lt.mpr hj]
  · simp [hj, Int.lt_of_not_ge hj]

theorem polyTime_labelsCone (kit : PolyTimeKit) {fn fr fG fx : Word → Word}
    (hn : TMPolyTime fn) (hr : TMPolyTime fr) (hG : TMPolyTime fG) (hx : TMPolyTime fx) :
    TMPolyTime (fun w => labelsConeWord (fn w) (fr w) (fG w) (fx w)) := by
  have hElem : TMPolyTime (fun s =>
      if (intLtWord (labelsJWord (fst (fst s)) (fst (sndWord (fst s))) (sndWord s) (sndWord (sndWord (fst s))))
        (encodeInt 0)).isEmpty then [true] else []) := by
    refine tmpoly_congr (fun s => ?_) (kit.ite (kit.comp kit.isEmpty (polyTime_intLt kit
      (polyTime_labelsJ kit (kit.comp kit.fst kit.fst) (kit.comp kit.fst (kit.comp kit.snd kit.fst))
        kit.snd (kit.comp kit.snd (kit.comp kit.snd kit.fst)))
      (kit.const (encodeInt 0)))) (kit.const [true]) (kit.const []))
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  exact polyTime_allTrueUnary kit hElem hr (kit.pair_fun hn (kit.pair_fun hG hx))

/-- Clean `Labels.FitsVec w x` checker using `intLtWord` in both directions. -/
def labelsFitsVecWord2 (wn w2PowInt wx : Word) : Word :=
  allTrueUnaryWord (fun s =>
    let v := listGetWord (sndWord s) (fst (fst s))
    let wB := sndWord (fst s)
    if (intLtWord wB v).isEmpty && (intLtWord v (intNegWord wB)).isEmpty then [true] else [])
    wn (pair wx w2PowInt)

theorem labelsFitsVecWord2_spec {n : ℕ} (B : ℕ) (x : Vec n) :
    (!(labelsFitsVecWord2 (unary n) (encodeInt (B : ℤ)) (encodeFinVec encodeInt x)).isEmpty) = true ↔
      ∀ j : Fin n, |x j| ≤ (B : ℤ) := by
  unfold labelsFitsVecWord2
  rw [allTrueUnaryWord_spec]
  refine forall_congr' fun j => ?_
  simp only [fst_pair, sndWord_pair]
  have hget : listGetWord (unary j.val) (encodeFinVec encodeInt x) = encodeInt (x j) := by
    unfold encodeFinVec
    rw [encodeList_eq_encodeList_id, listGetWord_encodeList j.val _ (by simp [j.isLt]),
      List.getElem_map, List.getElem_ofFn]
  rw [hget, intNegWord_encodeInt, intLtWord_encodeInt, intLtWord_encodeInt,
    not_isEmpty_ite_bool, Bool.and_eq_true, abs_le]
  have h1 : (boolWord (decide ((B : ℤ) < x j))).isEmpty = true ↔ x j ≤ (B : ℤ) := by
    by_cases h : (B : ℤ) < x j <;> simp [h, Int.not_lt, Int.le_of_not_gt]
  have h2 : (boolWord (decide (x j < -(B : ℤ)))).isEmpty = true ↔ -(B : ℤ) ≤ x j := by
    by_cases h : x j < -(B : ℤ) <;> simp [h, Int.not_lt, Int.le_of_not_gt]
  rw [h1, h2, and_comm]

theorem polyTime_labelsFitsVec2 (kit : PolyTimeKit) {fn fB fx : Word → Word}
    (hn : TMPolyTime fn) (hB : TMPolyTime fB) (hx : TMPolyTime fx) :
    TMPolyTime (fun w => labelsFitsVecWord2 (fn w) (fB w) (fx w)) := by
  have hElem : TMPolyTime (fun s =>
      let v := listGetWord (sndWord s) (fst (fst s))
      let wB := sndWord (fst s)
      if (intLtWord wB v).isEmpty && (intLtWord v (intNegWord wB)).isEmpty then [true] else []) := by
    have hv := polyTime_listGet kit kit.snd (kit.comp kit.fst kit.fst)
    have hwB := kit.comp kit.snd kit.fst
    have hc := polyTime_and kit (kit.comp kit.isEmpty (polyTime_intLt kit hwB hv))
      (kit.comp kit.isEmpty (polyTime_intLt kit hv (polyTime_intNeg kit hwB)))
    refine tmpoly_congr (fun s => ?_) (kit.ite hc (kit.const [true]) (kit.const []))
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]
  exact polyTime_allTrueUnary kit hElem hn (kit.pair_fun hx hB)

/-- Compute `encodeFinMatrix encodeInt (labelWithMask P M_mat tightMask x)` given `wMpows`
(list of `M_mat^j` for `j ≤ n`). -/
def labelWithMaskWord (wn wr wG wMpows wMask wx : Word) : Word :=
  ofFnUnaryWithWord (fun sj =>
    let wj := sndWord sj
    let wn' := fst (fst sj)
    let wr' := fst (sndWord (fst sj))
    let wG' := fst (sndWord (sndWord (fst sj)))
    let wMpows' := fst (sndWord (sndWord (sndWord (fst sj))))
    let wMask' := fst (sndWord (sndWord (sndWord (sndWord (fst sj)))))
    let wx' := sndWord (sndWord (sndWord (sndWord (sndWord (fst sj)))))
    let wPowX := intMatMulVecWord wn' (listGetWord wj wMpows') wx'
    ofFnUnaryWithWord (fun si =>
      let wi := sndWord si
      let wn'' := fst (fst si)
      let wG'' := fst (sndWord (fst si))
      let wMask'' := fst (sndWord (sndWord (fst si)))
      let wPX := sndWord (sndWord (sndWord (fst si)))
      if !(listGetWord wi wMask'').isEmpty then labelsJWord wn'' wG'' wi wPX else encodeInt 0)
      wr' (pair wn' (pair wG' (pair wMask' wPowX))))
    wn (pair wn (pair wr (pair wG (pair wMpows (pair wMask wx)))))

/-- Precompute `[M^0, M^1, ..., M^K]` (`wm = unary m`, `wK = unary K`, `wM = encodeFinMatrix encodeInt M`). -/
def intMatPowsListWord (wm wK wM : Word) : Word :=
  ofFnUnaryWithWord (fun s => intMatPowUnaryWord (fst (fst s)) (sndWord s) (sndWord (fst s)))
    (true :: wK) (pair wm wM)

theorem intMatPowsListWord_encode {m : ℕ} (K : ℕ) (M : Matrix (Fin m) (Fin m) ℤ) :
    intMatPowsListWord (unary m) (unary K) (encodeFinMatrix encodeInt M) =
      encodeList (encodeFinMatrix encodeInt) (List.ofFn fun t : Fin (K + 1) => M ^ t.val) := by
  unfold intMatPowsListWord
  rw [show true :: unary K = unary (K + 1) from rfl, ofFnUnaryWithWord_eq]
  conv_rhs => rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
  apply congrArg (encodeList id)
  apply List.map_congr_left
  intro t _
  simp only [fst_pair, sndWord_pair, Function.comp_apply, intMatPowUnaryWord_encodeFinMatrix]

theorem polyTime_intMatPowsList (kit : PolyTimeKit) {fm fK fM : Word → Word}
    (hm : TMPolyTime fm) (hK : TMPolyTime fK) (hM : TMPolyTime fM) :
    TMPolyTime (fun x => intMatPowsListWord (fm x) (fK x) (fM x)) :=
  polyTime_ofFnUnaryWith2 kit
    (polyTime_intMatPowUnary kit (kit.comp kit.fst kit.fst) kit.snd (kit.comp kit.snd kit.fst))
    (kit.comp (kit.cons true) hK) (kit.pair_fun hm hM)

theorem labelWithMaskWord_spec {n r : ℕ} (P : Rows n r) (M_mat : Matrix (Fin n) (Fin n) ℤ)
    (tightMask : Fin r → Bool) (x : Vec n) :
    labelWithMaskWord (unary n) (unary r)
        (encodeFinMatrix encodeInt (certGuardRow P M_mat))
        (intMatPowsListWord (unary n) (unary n) (encodeFinMatrix encodeInt M_mat))
        (encodeList id (List.ofFn fun i : Fin r => boolWord (tightMask i)))
        (encodeFinVec encodeInt x) =
      encodeFinMatrix encodeInt (labelWithMask P M_mat tightMask x) := by
  unfold labelWithMaskWord
  rw [intMatPowsListWord_encode, ofFnUnaryWithWord_eq]
  conv_rhs => unfold encodeFinMatrix; rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
  apply congrArg (encodeList id)
  apply List.map_congr_left
  intro j _
  simp only [fst_pair, sndWord_pair, Function.comp_apply]
  have hMpow : listGetWord (unary j.val)
      (encodeList (encodeFinMatrix encodeInt) (List.ofFn fun t : Fin (n + 1) => M_mat ^ t.val)) =
      encodeFinMatrix encodeInt (M_mat ^ j.val) := by
    rw [encodeList_eq_encodeList_id, listGetWord_encodeList j.val _ (by simp [Nat.lt_succ_of_lt j.isLt]),
      List.getElem_map, List.getElem_ofFn]
  rw [hMpow, intMatMulVecWord_encodeFin, ofFnUnaryWithWord_eq]
  conv_rhs => rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
  apply congrArg (encodeList id)
  apply List.map_congr_left
  intro i _
  simp only [fst_pair, sndWord_pair, Function.comp_apply,
    labelsJWord_spec, ← labels_power_matHom_eq M_mat j.val x]
  rw [listGetWord_encodeList i.val _ (by simp [i.isLt]), List.getElem_ofFn]
  unfold labelWithMask
  by_cases hi : tightMask i = true
  · simp [hi, boolWord]
  · simp [Bool.eq_false_iff.mpr hi, boolWord]

theorem polyTime_labelWithMask (kit : PolyTimeKit) {fn fr fG fMpows fMask fx : Word → Word}
    (hn : TMPolyTime fn) (hr : TMPolyTime fr) (hG : TMPolyTime fG)
    (hMpows : TMPolyTime fMpows) (hMask : TMPolyTime fMask) (hx : TMPolyTime fx) :
    TMPolyTime (fun w => labelWithMaskWord (fn w) (fr w) (fG w) (fMpows w) (fMask w) (fx w)) := by
  have hInnerElem : TMPolyTime (fun si =>
      let wi := sndWord si
      let wn'' := fst (fst si)
      let wG'' := fst (sndWord (fst si))
      let wMask'' := fst (sndWord (sndWord (fst si)))
      let wPX := sndWord (sndWord (sndWord (fst si)))
      if !(listGetWord wi wMask'').isEmpty then labelsJWord wn'' wG'' wi wPX else encodeInt 0) := by
    have hwi := kit.snd
    have hwn'' := kit.comp kit.fst kit.fst
    have hwG'' := kit.comp kit.fst (kit.comp kit.snd kit.fst)
    have hwMask'' := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd kit.fst))
    have hwPX := kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd kit.fst))
    refine tmpoly_congr (fun si => ?_)
      (kit.ite (polyTime_listGet kit hwi hwMask'')
        (polyTime_labelsJ kit hwn'' hwG'' hwi hwPX) (kit.const (encodeInt 0)))
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  have hOuterElem : TMPolyTime (fun sj =>
      let wj := sndWord sj
      let wn' := fst (fst sj)
      let wr' := fst (sndWord (fst sj))
      let wG' := fst (sndWord (sndWord (fst sj)))
      let wMpows' := fst (sndWord (sndWord (sndWord (fst sj))))
      let wMask' := fst (sndWord (sndWord (sndWord (sndWord (fst sj)))))
      let wx' := sndWord (sndWord (sndWord (sndWord (sndWord (fst sj)))))
      let wPowX := intMatMulVecWord wn' (listGetWord wj wMpows') wx'
      ofFnUnaryWithWord (fun si =>
        if !(listGetWord (sndWord si) (fst (sndWord (sndWord (fst si))))).isEmpty
        then labelsJWord (fst (fst si)) (fst (sndWord (fst si))) (sndWord si) (sndWord (sndWord (sndWord (fst si))))
        else encodeInt 0)
        wr' (pair wn' (pair wG' (pair wMask' wPowX)))) := by
    have hwj := kit.snd
    have hwn' := kit.comp kit.fst kit.fst
    have hwr' := kit.comp kit.fst (kit.comp kit.snd kit.fst)
    have hwG' := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd kit.fst))
    have hwMpows' := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd kit.fst)))
    have hwMask' := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd kit.fst))))
    have hwx' := kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd kit.fst))))
    have hwPowX := polyTime_intMatMulVec kit hwn' (polyTime_listGet kit hwj hwMpows') hwx'
    exact polyTime_ofFnUnaryWith2 kit hInnerElem hwr'
      (kit.pair_fun hwn' (kit.pair_fun hwG' (kit.pair_fun hwMask' hwPowX)))
  exact polyTime_ofFnUnaryWith2 kit hOuterElem hn
    (kit.pair_fun hn (kit.pair_fun hr (kit.pair_fun hG (kit.pair_fun hMpows (kit.pair_fun hMask hx)))))

/-- `Labels.Inside R a` (`wn = unary n`, `wr = unary r`, `wRInt = encodeInt (R : ℤ)`,
`wa = encodeFinMatrix encodeInt a`). -/
def labelsInsideWord (wn wr wRInt wa : Word) : Word :=
  allTrueUnaryWord (fun s =>
    let wj := sndWord s
    let wr' := fst (fst s)
    let wR' := fst (sndWord (fst s))
    let wa' := sndWord (sndWord (fst s))
    labelsFitsVecWord2 wr' wR' (listGetWord wj wa'))
    wn (pair wr (pair wRInt wa))

theorem labelsInsideWord_spec {n r : ℕ} (R : ℕ) (a : Labels.Label n r) :
    (!(labelsInsideWord (unary n) (unary r) (encodeInt (R : ℤ))
        (encodeFinMatrix encodeInt a)).isEmpty) = true ↔
      Labels.Inside R a := by
  unfold labelsInsideWord Labels.Inside
  rw [allTrueUnaryWord_spec]
  refine forall_congr' fun j => ?_
  simp only [fst_pair, sndWord_pair]
  have hrow : listGetWord (unary j.val) (encodeFinMatrix encodeInt a) = encodeFinVec encodeInt (a j) := by
    unfold encodeFinMatrix encodeFinVec
    rw [encodeList_eq_encodeList_id, listGetWord_encodeList j.val _ (by simp [j.isLt]),
      List.getElem_map, List.getElem_ofFn]
  rw [hrow, labelsFitsVecWord2_spec]
  refine forall_congr' fun i => ?_
  rw [abs_le]
  omega

theorem polyTime_labelsInside (kit : PolyTimeKit) {fn fr fR fa : Word → Word}
    (hn : TMPolyTime fn) (hr : TMPolyTime fr) (hR : TMPolyTime fR) (ha : TMPolyTime fa) :
    TMPolyTime (fun w => labelsInsideWord (fn w) (fr w) (fR w) (fa w)) := by
  have hElem := polyTime_labelsFitsVec2 kit (kit.comp kit.fst kit.fst)
    (kit.comp kit.fst (kit.comp kit.snd kit.fst))
    (polyTime_listGet kit kit.snd (kit.comp kit.snd (kit.comp kit.snd kit.fst)))
  exact polyTime_allTrueUnary kit hElem hn (kit.pair_fun hr (kit.pair_fun hR ha))

/-- Advance one row of Pascal's triangle: `[C(t,0), ..., C(t,t)] ↦ [C(t+1,0), ..., C(t+1,t+1)]`. -/
def pascalStepWord (wRow : Word) : Word :=
  let wm := listLengthUnaryWord wRow
  ofFnUnaryWithWord (fun s =>
    let wj := sndWord s
    let wr := fst (fst s)
    let wm' := sndWord (fst s)
    if wj.isEmpty then encodeNat 1
    else if wj == wm' then encodeNat 1
    else natAddWord (getNatAtWord wm' wr (unaryToNatWord wj.tail))
      (getNatAtWord wm' wr (unaryToNatWord wj)))
    (true :: wm) (pair wRow wm)

theorem pascalStepWord_encodeList (t : ℕ) :
    pascalStepWord (encodeList encodeNat (List.ofFn fun j : Fin (t + 1) => t.choose j.val)) =
      encodeList encodeNat (List.ofFn fun j : Fin (t + 2) => (t + 1).choose j.val) := by
  unfold pascalStepWord
  dsimp only
  have hlen : listLengthUnaryWord (encodeList encodeNat (List.ofFn fun j : Fin (t + 1) => t.choose j.val)) =
      unary (t + 1) := by
    rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map, List.length_ofFn]
  rw [hlen, show true :: unary (t + 1) = unary (t + 2) from rfl, ofFnUnaryWithWord_eq]
  conv_rhs => rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
  apply congrArg (encodeList id)
  apply List.map_congr_left
  intro j _
  simp only [fst_pair, sndWord_pair, Function.comp_apply]
  cases hj : j.val with
  | zero => simp [unary]
  | succ m =>
    have hne : (unary (m + 1)).isEmpty = false := rfl
    rw [if_neg (by simp [hne])]
    by_cases hm : m + 1 = t + 1
    · rw [hm, beq_self_eq_true, if_pos rfl, Nat.choose_self]
    · have hbeq : (unary (m + 1) == unary (t + 1)) = false :=
        beq_eq_false_iff_ne.mpr fun h => hm (unary_injective h)
      have hm_lt : m < t + 1 := by omega
      have hm1_lt : m + 1 < t + 1 := by omega
      rw [if_neg (by simp [hbeq])]
      have htl : (unary (m + 1)).tail = unary m := rfl
      rw [htl, unaryToNatWord_unary, unaryToNatWord_unary,
        show unary (t + 1) = unary (List.ofFn fun j : Fin (t + 1) => t.choose j.val).length from by simp,
        getNatAtWord_encodeList (by simp [hm_lt]),
        getNatAtWord_encodeList (by simp [hm1_lt]),
        List.getElem_ofFn, List.getElem_ofFn, natAddWord_encodeNat, Nat.choose_succ_succ]

theorem polyTime_pascalStep (kit : PolyTimeKit) {fRow : Word → Word} (hRow : TMPolyTime fRow) :
    TMPolyTime (fun x => pascalStepWord (fRow x)) := by
  have hwm := polyTime_listLengthUnary kit hRow
  have hElem : TMPolyTime (fun s =>
      let wj := sndWord s
      let wr := fst (fst s)
      let wm' := sndWord (fst s)
      if wj.isEmpty then encodeNat 1
      else if wj == wm' then encodeNat 1
      else natAddWord (getNatAtWord wm' wr (unaryToNatWord wj.tail))
        (getNatAtWord wm' wr (unaryToNatWord wj))) := by
    have hwj := kit.snd
    have hwr := kit.comp kit.fst kit.fst
    have hwm' := kit.comp kit.snd kit.fst
    have hadd := polyTime_natAdd kit
      (polyTime_getNatAt kit hwm' hwr (polyTime_unaryToNat kit (kit.comp kit.tail hwj)))
      (polyTime_getNatAt kit hwm' hwr (polyTime_unaryToNat kit hwj))
    refine tmpoly_congr (fun s => ?_)
      (kit.ite (kit.comp kit.isEmpty hwj) (kit.const (encodeNat 1))
        (kit.ite (kit.wordEq hwj hwm') (kit.const (encodeNat 1)) hadd))
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  exact polyTime_ofFnUnaryWith2 kit hElem (kit.comp (kit.cons true) hwm) (kit.pair_fun hRow hwm)

/-- Compute row `k` of Pascal's triangle `[C(k,0), ..., C(k,k)]` (`wk = unary k`). -/
def pascalRowWord (wk : Word) : Word :=
  (pascalStepWord^[wk.length]) (encodeList encodeNat [1])

theorem pascalRowWord_unary (k : ℕ) :
    pascalRowWord (unary k) = encodeList encodeNat (List.ofFn fun j : Fin (k + 1) => k.choose j.val) := by
  unfold pascalRowWord
  rw [length_unary]
  induction k with
  | zero => simp [List.ofFn_succ]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pascalStepWord_encodeList]

theorem polyTime_pascalRow (kit : PolyTimeKit) {fk : Word → Word} (hk : TMPolyTime fk) :
    TMPolyTime (fun x => pascalRowWord (fk x)) := by
  obtain ⟨cK, kK, hbK⟩ := tmpoly_length_bound hk
  let BK := fun n => _root_.Complexity.powerBound cK kK n
  let Btot : ℕ → ℕ := fun n => (BK n + 1) * (2 * (BK n + 2) + 2)
  have hBK : TMPolyBound BK := polyBound_power cK kK
  have hBtot : TMPolyBound Btot :=
    polyBound_mul (polyBound_addConst hBK 1) (polyBound_addConst (polyBound_constMul 2 (polyBound_addConst hBK 2)) 2)
  have hloop := kit.boundedLoop (kit.const (encodeList encodeNat [1])) (polyTime_pascalStep kit kit.id)
    (kit.comp kit.unaryLen hk) hBtot (fun x i hi => by
      have hi_le : i ≤ BK x.length := hi.trans (hbK x)
      have hiter : (pascalStepWord^[i]) (encodeList encodeNat [1]) =
          encodeList encodeNat (List.ofFn fun j : Fin (i + 1) => i.choose j.val) := by
        simpa [pascalRowWord, length_unary] using pascalRowWord_unary i
      rw [hiter]
      refine (Decision.length_encodeList_le (enc := encodeNat)
        (xs := List.ofFn fun j : Fin (i + 1) => i.choose j.val) (B := BK x.length + 2)
        (fun c hc => by
          rw [List.mem_ofFn] at hc
          rcases hc with ⟨j, rfl⟩
          have hch : i.choose j.val ≤ 2 ^ i := by
            calc i.choose j.val ≤ ∑ m ∈ Finset.range (i + 1), i.choose m :=
                  Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                    (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.lt_succ_iff.mp j.isLt)))
              _ = 2 ^ i := Nat.sum_range_choose i
          exact (Decision.length_encodeNat_le_of_le (hch.trans (Nat.pow_le_pow_right (by decide) hi_le))).trans (by omega))).trans ?_
      dsimp only [Btot]
      rw [List.length_ofFn]
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hi_le 1))
  exact hloop

/-- Compute `encodeInt ((certChainMat M_mat C_bas d_A k) i l)` as `encodeIntPoly D_p` (`k ≤ D_p`),
given precomputed `wMpows = intMatPowsListWord wn wk wM`, `wPascal = pascalRowWord wk`. -/
def certChainEntryWord (wDp wn wMpows wC wdA wk wPascal wi wl : Word) : Word :=
  ofFnUnaryWithWord (fun sm =>
    let wm := sndWord sm
    let wk' := fst (fst sm)
    let wMpows' := fst (sndWord (fst sm))
    let wC' := fst (sndWord (sndWord (fst sm)))
    let wdA' := fst (sndWord (sndWord (sndWord (fst sm))))
    let wPas' := fst (sndWord (sndWord (sndWord (sndWord (fst sm)))))
    let wn' := fst (sndWord (sndWord (sndWord (sndWord (sndWord (fst sm))))))
    let wi' := fst (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (fst sm)))))))
    let wl' := sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (fst sm)))))))
    if !(unaryLeWord wm wk').isEmpty then
      let ws := unarySubWord wk' wm
      let wColIdx := wdA' ++ wl'
      if !(unaryLtWord wColIdx wn').isEmpty then
        let wCol := ofFnUnaryWithWord (fun sr =>
          listGetWord (fst (fst sr)) (listGetWord (sndWord sr) (sndWord (fst sr)))) wn' (pair wColIdx wC')
        let wVec := intMatMulVecWord wn' (listGetWord ws wMpows') wCol
        let wvs := listGetWord wi' wVec
        let wsign := intPowWord wm (encodeInt (-1))
        let wbin := intOfNatWord (getNatAtWord (true :: wk') wPas' (unaryToNatWord ws))
        intMulWord (intMulWord wsign wbin) wvs
      else encodeInt 0
    else encodeInt 0)
    (true :: wDp) (pair wk (pair wMpows (pair wC (pair wdA (pair wPascal (pair wn (pair wi wl)))))))

theorem certChainEntryWord_spec {D_p n : ℕ} (M_mat C_bas : Matrix (Fin n) (Fin n) ℤ)
    (d_A k : ℕ) (_hk : k ≤ D_p) (i l : Fin n) :
    certChainEntryWord (unary D_p) (unary n)
        (intMatPowsListWord (unary n) (unary k) (encodeFinMatrix encodeInt M_mat))
        (encodeFinMatrix encodeInt C_bas) (unary d_A) (unary k)
        (pascalRowWord (unary k)) (unary i.val) (unary l.val) =
      Decision.encodeIntPoly D_p (certChainMat M_mat C_bas d_A k i l) := by
  unfold certChainEntryWord
  rw [intMatPowsListWord_encode, pascalRowWord_unary, show true :: unary D_p = unary (D_p + 1) from rfl,
    ofFnUnaryWithWord_eq]
  conv_rhs => unfold Decision.encodeIntPoly; rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
  apply congrArg (encodeList id)
  apply List.map_congr_left
  intro m _
  simp only [fst_pair, sndWord_pair, Function.comp_apply, unaryLeWord_eq, length_unary,
    not_isEmpty_boolWord, decide_eq_true_eq]
  have hcoeff : (certChainMat M_mat C_bas d_A k i l).coeff m.val =
      if m.val ≤ k then
        (-1 : ℤ) ^ m.val * (k.choose (k - m.val) : ℤ) *
          (if h : d_A + l.val < n then
            ((M_mat ^ (k - m.val)) *ᵥ (fun r0 => C_bas r0 ⟨d_A + l.val, h⟩)) i
           else 0)
      else 0 := by
    unfold certChainMat
    rw [Polynomial.finsetSum_coeff]
    by_cases hmk : m.val ≤ k
    · rw [if_pos hmk, Finset.sum_eq_single (k - m.val)]
      · simp only [Polynomial.coeff_C_mul_X_pow]
        rw [if_pos (by omega), show k - (k - m.val) = m.val by omega]
      · intro s hs hne
        have hs_le : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
      · intro hmem
        exact absurd (Finset.mem_range.mpr (by omega)) hmem
    · rw [if_neg hmk, Finset.sum_eq_zero]
      intro s hs
      have hs_le : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
  rw [hcoeff]
  by_cases hmk : m.val ≤ k
  · rw [if_pos hmk, if_pos hmk, unarySubWord_unary]
    have hadd : unary d_A ++ unary l.val = unary (d_A + l.val) := unary_add_u _ _
    rw [hadd, unaryLtWord_eq, length_unary, length_unary, not_isEmpty_boolWord]
    by_cases hdl : d_A + l.val < n
    · rw [if_pos (decide_eq_true hdl), dif_pos hdl]
      have hcol : ofFnUnaryWithWord (fun sr =>
          listGetWord (fst (fst sr)) (listGetWord (sndWord sr) (sndWord (fst sr)))) (unary n)
          (pair (unary (d_A + l.val)) (encodeFinMatrix encodeInt C_bas)) =
          encodeFinVec encodeInt (fun r0 => C_bas r0 ⟨d_A + l.val, hdl⟩) := by
        rw [ofFnUnaryWithWord_eq]
        conv_rhs => unfold encodeFinVec; rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
        apply congrArg (encodeList id)
        apply List.map_congr_left
        intro r0 _
        simp only [fst_pair, sndWord_pair, Function.comp_apply]
        unfold encodeFinMatrix
        rw [encodeList_eq_encodeList_id, listGetWord_encodeList r0.val _ (by simp [r0.isLt]),
          List.getElem_map, List.getElem_ofFn,
          encodeList_eq_encodeList_id, listGetWord_encodeList (d_A + l.val) _ (by simp [hdl]),
          List.getElem_map, List.getElem_ofFn]
      have hMpow : listGetWord (unary (k - m.val))
          (encodeList (encodeFinMatrix encodeInt) (List.ofFn fun t : Fin (k + 1) => M_mat ^ t.val)) =
          encodeFinMatrix encodeInt (M_mat ^ (k - m.val)) := by
        rw [encodeList_eq_encodeList_id, listGetWord_encodeList (k - m.val) _ (by simp),
          List.getElem_map, List.getElem_ofFn]
      have hvs : listGetWord (unary i.val)
          (encodeFinVec encodeInt ((M_mat ^ (k - m.val)) *ᵥ (fun r0 => C_bas r0 ⟨d_A + l.val, hdl⟩))) =
          encodeInt (((M_mat ^ (k - m.val)) *ᵥ (fun r0 => C_bas r0 ⟨d_A + l.val, hdl⟩)) i) := by
        unfold encodeFinVec
        rw [encodeList_eq_encodeList_id, listGetWord_encodeList i.val _ (by simp [i.isLt]),
          List.getElem_map, List.getElem_ofFn]
      have hbin : getNatAtWord (true :: unary k)
          (encodeList encodeNat (List.ofFn fun j : Fin (k + 1) => k.choose j.val))
          (unaryToNatWord (unary (k - m.val))) = encodeNat (k.choose (k - m.val)) := by
        rw [unaryToNatWord_unary, show true :: unary k = unary (k + 1) from rfl,
          show unary (k + 1) = unary (List.ofFn fun j : Fin (k + 1) => k.choose j.val).length from by simp,
          getNatAtWord_encodeList (by simp), List.getElem_ofFn]
      rw [hcol, hMpow, intMatMulVecWord_encodeFin, hvs, hbin, intPowWord_encodeInt,
        intOfNatWord_encodeNat, intMulWord_encodeInt, intMulWord_encodeInt]
    · rw [if_neg (by simp [hdl]), dif_neg hdl, mul_zero]
  · rw [if_neg hmk, if_neg hmk]

theorem polyTime_certChainEntry (kit : PolyTimeKit)
    {fDp fn fMpows fC fdA fk fPas fi fl : Word → Word}
    (hDp : TMPolyTime fDp) (hn : TMPolyTime fn) (hMpows : TMPolyTime fMpows) (hC : TMPolyTime fC)
    (hdA : TMPolyTime fdA) (hk : TMPolyTime fk) (hPas : TMPolyTime fPas) (fi_pt : TMPolyTime fi)
    (fl_pt : TMPolyTime fl) :
    TMPolyTime (fun x => certChainEntryWord (fDp x) (fn x) (fMpows x) (fC x) (fdA x) (fk x)
      (fPas x) (fi x) (fl x)) := by
  have hColElem := polyTime_listGet kit (kit.comp kit.fst kit.fst)
    (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst))
  have hElem : TMPolyTime (fun sm =>
      let wm := sndWord sm
      let wk' := fst (fst sm)
      let wMpows' := fst (sndWord (fst sm))
      let wC' := fst (sndWord (sndWord (fst sm)))
      let wdA' := fst (sndWord (sndWord (sndWord (fst sm))))
      let wPas' := fst (sndWord (sndWord (sndWord (sndWord (fst sm)))))
      let wn' := fst (sndWord (sndWord (sndWord (sndWord (sndWord (fst sm))))))
      let wi' := fst (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (fst sm)))))))
      let wl' := sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (fst sm)))))))
      if !(unaryLeWord wm wk').isEmpty then
        let ws := unarySubWord wk' wm
        let wColIdx := wdA' ++ wl'
        if !(unaryLtWord wColIdx wn').isEmpty then
          let wCol := ofFnUnaryWithWord (fun sr =>
            listGetWord (fst (fst sr)) (listGetWord (sndWord sr) (sndWord (fst sr)))) wn' (pair wColIdx wC')
          let wVec := intMatMulVecWord wn' (listGetWord ws wMpows') wCol
          let wvs := listGetWord wi' wVec
          let wsign := intPowWord wm (encodeInt (-1))
          let wbin := intOfNatWord (getNatAtWord (true :: wk') wPas' (unaryToNatWord ws))
          intMulWord (intMulWord wsign wbin) wvs
        else encodeInt 0
      else encodeInt 0) := by
    have hwm := kit.snd
    have hwk' := kit.comp kit.fst kit.fst
    have hwMpows' := kit.comp kit.fst (kit.comp kit.snd kit.fst)
    have hwC' := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd kit.fst))
    have hwdA' := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd kit.fst)))
    have hwPas' := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd kit.fst))))
    have hwn' := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd kit.fst)))))
    have hwi' := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd kit.fst))))))
    have hwl' := kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd kit.fst))))))
    have hws := polyTime_unarySub kit hwk' hwm
    have hwColIdx := kit.append hwdA' hwl'
    have hwCol := polyTime_ofFnUnaryWith2 kit hColElem hwn' (kit.pair_fun hwColIdx hwC')
    have hwVec := polyTime_intMatMulVec kit hwn' (polyTime_listGet kit hws hwMpows') hwCol
    have hwvs := polyTime_listGet kit hwi' hwVec
    have hwsign := polyTime_intPow kit hwm (kit.const (encodeInt (-1)))
    have hwbin := polyTime_intOfNat kit
      (polyTime_getNatAt kit (kit.comp (kit.cons true) hwk') hwPas' (polyTime_unaryToNat kit hws))
    have hbody := polyTime_intMul kit (polyTime_intMul kit hwsign hwbin) hwvs
    have hinner := kit.ite (polyTime_unaryLt kit hwColIdx hwn') hbody (kit.const (encodeInt 0))
    refine tmpoly_congr (fun sm => ?_) (kit.ite (polyTime_unaryLe kit hwm hwk') hinner (kit.const (encodeInt 0)))
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  exact polyTime_ofFnUnaryWith2 kit hElem (kit.comp (kit.cons true) hDp)
    (kit.pair_fun hk (kit.pair_fun hMpows (kit.pair_fun hC (kit.pair_fun hdA
      (kit.pair_fun hPas (kit.pair_fun hn (kit.pair_fun fi_pt fl_pt)))))))

/-- Compute `encodeFinVec encodeInt (intPolyEvalMatVec T p v)` given `wTpows = intMatPowsListWord wn wDp wT`. -/
def intPolyEvalMatVecWord (wDp wn wTpows wp wv : Word) : Word :=
  let wD1 := true :: wDp
  let wTvec := ofFnUnaryWithWord (fun sk =>
    let wTp := listGetWord (sndWord sk) (fst (sndWord (fst sk)))
    intMatMulVecWord (fst (fst sk)) wTp (sndWord (sndWord (fst sk)))) wD1 (pair wn (pair wTpows wv))
  ofFnUnaryWithWord (fun si =>
    let wi := sndWord si
    let wD1' := fst (fst si)
    let wp' := fst (sndWord (fst si))
    let wTv' := sndWord (sndWord (fst si))
    let wcol := ofFnUnaryWithWord (fun sk =>
      listGetWord (fst (fst sk)) (listGetWord (sndWord sk) (sndWord (fst sk)))) wD1' (pair wi wTv')
    intDotWord wD1' wp' wcol)
    wn (pair wD1 (pair wp wTvec))

theorem intPolyEvalMatVecWord_spec {D_p n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    (p : ℤ[X]) (hp : p.natDegree ≤ D_p) (v : Fin n → ℤ) :
    intPolyEvalMatVecWord (unary D_p) (unary n)
        (intMatPowsListWord (unary n) (unary D_p) (encodeFinMatrix encodeInt T))
        (Decision.encodeIntPoly D_p p) (encodeFinVec encodeInt v) =
      encodeFinVec encodeInt (intPolyEvalMatVec T p v) := by
  unfold intPolyEvalMatVecWord
  dsimp only
  rw [intMatPowsListWord_encode]
  have hTvec : ofFnUnaryWithWord (fun sk =>
      intMatMulVecWord (fst (fst sk)) (listGetWord (sndWord sk) (fst (sndWord (fst sk)))) (sndWord (sndWord (fst sk))))
      (true :: unary D_p)
      (pair (unary n) (pair (encodeList (encodeFinMatrix encodeInt) (List.ofFn fun t : Fin (D_p + 1) => T ^ t.val))
        (encodeFinVec encodeInt v))) =
      encodeList id (List.ofFn fun k : Fin (D_p + 1) => encodeFinVec encodeInt ((T ^ k.val) *ᵥ v)) := by
    rw [show true :: unary D_p = unary (D_p + 1) from rfl, ofFnUnaryWithWord_eq]
    conv_rhs => rw [List.ofFn_eq_map]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro k _
    simp only [fst_pair, sndWord_pair]
    have hTp : listGetWord (unary k.val)
        (encodeList (encodeFinMatrix encodeInt) (List.ofFn fun t : Fin (D_p + 1) => T ^ t.val)) =
        encodeFinMatrix encodeInt (T ^ k.val) := by
      rw [encodeList_eq_encodeList_id, listGetWord_encodeList k.val _ (by simp [k.isLt]),
        List.getElem_map, List.getElem_ofFn]
    rw [hTp, intMatMulVecWord_encodeFin]
  rw [hTvec, ofFnUnaryWithWord_eq]
  conv_rhs => unfold encodeFinVec; rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
  apply congrArg (encodeList id)
  apply List.map_congr_left
  intro i _
  simp only [fst_pair, sndWord_pair, Function.comp_apply]
  have hcol : ofFnUnaryWithWord (fun sk =>
      listGetWord (fst (fst sk)) (listGetWord (sndWord sk) (sndWord (fst sk))))
      (true :: unary D_p)
      (pair (unary i.val) (encodeList id (List.ofFn fun k : Fin (D_p + 1) =>
        encodeFinVec encodeInt ((T ^ k.val) *ᵥ v)))) =
      encodeFinVec encodeInt (fun k : Fin (D_p + 1) => ((T ^ k.val) *ᵥ v) i) := by
    rw [show true :: unary D_p = unary (D_p + 1) from rfl, ofFnUnaryWithWord_eq]
    conv_rhs => unfold encodeFinVec; rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro k _
    simp only [fst_pair, sndWord_pair, Function.comp_apply]
    rw [listGetWord_encodeList k.val _ (by simp [k.isLt]), List.getElem_ofFn]
    unfold encodeFinVec
    rw [encodeList_eq_encodeList_id, listGetWord_encodeList i.val _ (by simp [i.isLt]),
      List.getElem_map, List.getElem_ofFn]
  have hp_eq : Decision.encodeIntPoly D_p p = encodeFinVec encodeInt (fun k : Fin (D_p + 1) => p.coeff k.val) := rfl
  rw [hcol, show true :: unary D_p = unary (D_p + 1) from rfl, hp_eq, intDotWord_encodeFinVec]
  congr 1
  unfold intPolyEvalMatVec
  rw [Finset.sum_apply, Fin.sum_univ_eq_sum_range (fun k => p.coeff k * ((T ^ k) *ᵥ v) i) (D_p + 1),
    ← Finset.sum_range_add_sum_Ico _ (Nat.add_le_add_right hp 1)]
  have hzero : ∑ k ∈ Finset.Ico (p.natDegree + 1) (D_p + 1), p.coeff k * ((T ^ k) *ᵥ v) i = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le (Finset.mem_Ico.mp hk).1), zero_mul]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun k _ => by simp

theorem polyTime_intPolyEvalMatVec (kit : PolyTimeKit) {fDp fn fTpows fp fv : Word → Word}
    (hDp : TMPolyTime fDp) (hn : TMPolyTime fn) (hTpows : TMPolyTime fTpows)
    (hp : TMPolyTime fp) (hv : TMPolyTime fv) :
    TMPolyTime (fun x => intPolyEvalMatVecWord (fDp x) (fn x) (fTpows x) (fp x) (fv x)) := by
  have hD1 := kit.comp (kit.cons true) hDp
  have hTvecElem := polyTime_intMatMulVec kit (kit.comp kit.fst kit.fst)
    (polyTime_listGet kit kit.snd (kit.comp kit.fst (kit.comp kit.snd kit.fst)))
    (kit.comp kit.snd (kit.comp kit.snd kit.fst))
  have hTvec := polyTime_ofFnUnaryWith2 kit hTvecElem hD1 (kit.pair_fun hn (kit.pair_fun hTpows hv))
  have hColElem := polyTime_listGet kit (kit.comp kit.fst kit.fst)
    (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst))
  have hOutElem := polyTime_intDot kit (kit.comp kit.fst kit.fst)
    (kit.comp kit.fst (kit.comp kit.snd kit.fst))
    (polyTime_ofFnUnaryWith2 kit hColElem (kit.comp kit.fst kit.fst)
      (kit.pair_fun kit.snd (kit.comp kit.snd (kit.comp kit.snd kit.fst))))
  exact polyTime_ofFnUnaryWith2 kit hOutElem hn (kit.pair_fun hD1 (kit.pair_fun hp hTvec))

/-- Sum of an encoded list of degree-`≤ D_p` polynomials (`wDp = unary D_p`, `wL = encodeList (encodeIntPoly D_p) ps`). -/
def intPolySumListWord (wDp wL : Word) : Word :=
  let wLen := listLengthUnaryWord wL
  ofFnUnaryWithWord (fun sk =>
    let wk := sndWord sk
    let wL' := fst (fst sk)
    let wLen' := sndWord (fst sk)
    intListSumWord (ofFnUnaryWithWord (fun si =>
      listGetWord (fst (fst si)) (listGetWord (sndWord si) (sndWord (fst si)))) wLen' (pair wk wL')))
    (true :: wDp) (pair wL wLen)

theorem intPolySumListWord_encodeList {D_p : ℕ} (ps : List ℤ[X]) :
    intPolySumListWord (unary D_p) (encodeList (Decision.encodeIntPoly D_p) ps) =
      Decision.encodeIntPoly D_p ps.sum := by
  unfold intPolySumListWord
  dsimp only
  have hlen : listLengthUnaryWord (encodeList (Decision.encodeIntPoly D_p) ps) = unary ps.length := by
    rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map]
  rw [hlen, show true :: unary D_p = unary (D_p + 1) from rfl, ofFnUnaryWithWord_eq]
  conv_rhs => unfold Decision.encodeIntPoly; rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
  apply congrArg (encodeList id)
  apply List.map_congr_left
  intro k _
  simp only [fst_pair, sndWord_pair, Function.comp_apply, ofFnUnaryWithWord_eq]
  have hcoeffs : encodeList id ((List.finRange ps.length).map fun i : Fin ps.length =>
      listGetWord (unary k.val) (listGetWord (unary i.val) (encodeList (Decision.encodeIntPoly D_p) ps))) =
      encodeList encodeInt (List.ofFn fun i : Fin ps.length => ps[i.val].coeff k.val) := by
    conv_rhs => rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    rw [encodeList_eq_encodeList_id, listGetWord_encodeList i.val _ (by simp [i.isLt]), List.getElem_map]
    unfold Decision.encodeIntPoly
    rw [encodeList_eq_encodeList_id, listGetWord_encodeList k.val _ (by simp [k.isLt]),
      List.getElem_map, List.getElem_ofFn]
  rw [hcoeffs, intListSumWord_encodeList, List.sum_ofFn]
  congr 1
  clear * -
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.length_cons] at *
    simp only [List.sum_cons, Polynomial.coeff_add, Fin.sum_univ_succ, List.getElem_cons_zero,
      Fin.val_zero, List.getElem_cons_succ, Fin.val_succ, ih]

theorem polyTime_intPolySumList (kit : PolyTimeKit) {fDp fL : Word → Word}
    (hDp : TMPolyTime fDp) (hL : TMPolyTime fL) :
    TMPolyTime (fun x => intPolySumListWord (fDp x) (fL x)) := by
  have hInner := polyTime_listGet kit (kit.comp kit.fst kit.fst)
    (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst))
  have hOuter := polyTime_intListSum kit
    (polyTime_ofFnUnaryWith2 kit hInner (kit.comp kit.snd kit.fst) (kit.pair_fun kit.snd (kit.comp kit.fst kit.fst)))
  exact polyTime_ofFnUnaryWith2 kit hOuter (kit.comp (kit.cons true) hDp)
    (kit.pair_fun hL (polyTime_listLengthUnary kit hL))

end WidthAndLabelWordOps

end SLC.Unconditional.VerifiersB
end

