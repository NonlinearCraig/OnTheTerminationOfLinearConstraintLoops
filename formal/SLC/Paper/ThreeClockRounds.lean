import SLC.Paper.ThreeClockTable

/-! Appendix B. Adapted from programs/rc3-lean/Rounds.lean. -/

namespace RC3

def initState (m : Nat) (c d : Int) : X :=
  ⟨ready (valN m), prep (valN m-2), cz, storeReg m c, storeReg m d⟩

def firstSlot (u v : Op) : Slot := ⟨active,load12,begin4,front u,front v⟩
def secondSlot (u v : Op) (stop : Bool) : Slot :=
  ⟨if stop then still else begin2, active, load12, restore u,restore v⟩
def thirdSlot (stop : Bool) : Slot :=
  if stop then ⟨still,still,active,pay (-1),pay (-1)⟩
  else ⟨loadNext,begin3,active,addR,addR⟩

def mid1 (m : Nat) (u v : Op) (c d : Int) : X :=
  ⟨cz, ready (valN m), prep (valN m-2), tmpReg m u c, tmpReg m v d⟩
def mid2 (m : Nat) (b : Bool) (c d : Int) : X :=
  ⟨if b then cz else prep (valN m), cz, ready (valN m), storeReg m c, storeReg m d⟩

def runWord (u v : Op) (b : Bool) : Word :=
  emit (firstSlot u v) ++ (emit (secondSlot u v b) ++ (emit (thirdSlot b) ++ []))

theorem caps_word (u v : Op) (b : Bool) : Caps (runWord u v b) := by
  cases b <;>
    simp [Caps, runWord, emit, firstSlot, secondSlot, thirdSlot, pack, atPos, Tok.cmd, bounded,
      active, begin4, begin3, begin2, load12, loadNext, still, az]

theorem runFirst (m : Nat) (c d : Int) (u v : Op) (stop : Bool)
    (hc : small m c) (hd : small m d) {z : X} (fz : safe z) :
    Exec (runWord u v stop) (initState m c d) z ↔
      u.allows c ∧ v.allows d ∧
      Exec (emit (secondSlot u v stop) ++ (emit (thirdSlot stop) ++ [])) (mid1 m u v c d) z := by
  have act : On (firstSlot u v) (initState m c d) m := .inl ⟨rfl,rfl⟩
  have planned (a : u.allows c) (b : v.allows d) :
      full (firstSlot u v) (initState m c d) (m+2) (mid1 m u v c d) :=
    combine (act_plan m) (load_plan m) (head_plan m)
      (front_plan m u c hc a) (front_plan m v d hd b)
  have eq := force_slot act (l := emit (secondSlot u v stop) ++ (emit (thirdSlot stop) ++ []))
    (caps_word u v stop) fz
  unfold runWord
  rw [eq]
  constructor
  · rintro ⟨o,h⟩
    have a := valid_op m u c hc o.2.2.2.2.2.1.2.2.2.1
    have b := valid_op m v d hd o.2.2.2.2.2.1.2.2.2.2
    rw [(planned a b).2] at h
    exact ⟨a,b,h⟩
  · rintro ⟨a,b,h⟩
    exact ⟨(planned a b).1, by rw [(planned a b).2]; exact h⟩

theorem caps_tail {l w : Word} (h : Caps (l ++ w)) : Caps w :=
  fun _ ht => h _ (List.mem_append_right _ ht)

theorem second_eq (m : Nat) (c d : Int) (u v : Op) (stop : Bool)
    (hc : small m c) (hd : small m d) (a : u.allows c) (b : v.allows d)
    {z : X} (fz : safe z) :
    Exec (emit (secondSlot u v stop) ++ (emit (thirdSlot stop) ++ [])) (mid1 m u v c d) z ↔
    Exec (emit (thirdSlot stop) ++ []) (mid2 m stop (c + u.change) (d + v.change)) z := by
  have on : On (secondSlot u v stop) (mid1 m u v c d) m := .inr (.inl ⟨rfl,rfl⟩)
  apply slot_exact on (caps_tail (l := emit (firstSlot u v)) (caps_word u v stop)) fz
  apply combine
  · cases stop
    · exact long_plan m
    · exact still_plan m
  · exact act_plan m
  · exact load_plan m
  · exact second_plan m u c hc a
  · exact second_plan m v d hd b

theorem empty_iff {x z : X} : Exec [] x z ↔ x = z := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .nil _

theorem ordinary (m : Nat) (c d : Int) (u v : Op)
    (hc : small m c) (hd : small m d) {z : X} (fz : safe z) :
    Exec (runWord u v false) (initState m c d) z ↔
    u.allows c ∧ v.allows d ∧ initState (m+1) (c+u.change) (d+v.change) = z := by
  rw [runFirst m c d u v false hc hd fz]
  have aux (a : u.allows c) (b : v.allows d) :
      Exec (emit (secondSlot u v false) ++ (emit (thirdSlot false) ++ [])) (mid1 m u v c d) z ↔
      initState (m+1) (c+u.change) (d+v.change) = z := by
    rw [second_eq m c d u v false hc hd a b fz]
    have on : On (thirdSlot false) (mid2 m false (c+u.change) (d+v.change)) m :=
      .inr (.inr ⟨rfl,rfl⟩)
    have pl : full (thirdSlot false) (mid2 m false (c+u.change) (d+v.change)) (m+2)
        (initState (m+1) (c+u.change) (d+v.change)) :=
      combine (next_plan m) (carry_plan m) (act_plan m)
        (add_plan m _ (small_step m c u hc a)) (add_plan m _ (small_step m d v hd b))
    have caps := caps_tail (l := emit (firstSlot u v)) (w := emit (secondSlot u v false) ++
      (emit (thirdSlot false) ++ [])) (caps_word u v false)
    rw [slot_exact on (l := []) (caps_tail (l := emit (secondSlot u v false)) caps) fz pl, empty_iff]
  exact ⟨fun ⟨a,b,h⟩ => ⟨a,b,(aux a b).mp h⟩, fun ⟨a,b,h⟩ => ⟨a,b,(aux a b).mpr h⟩⟩

theorem terminal (m : Nat) (c d : Int) (hc : small m c) (hd : small m d)
    {z : X} (fz : safe z) :
    Exec (runWord .keep .keep true) (initState m c d) z ↔ c = 0 ∧ d = 0 ∧ blank = z := by
  have a : Op.keep.allows c := by simp [Op.allows]
  have b : Op.keep.allows d := by simp [Op.allows]
  rw [runFirst m c d _ _ true hc hd fz, and_iff_right a, and_iff_right b,
      second_eq m c d _ _ true hc hd a b fz]
  simp only [Op.change, Int.add_zero]
  have on : On (thirdSlot true) (mid2 m true c d) m := .inr (.inr ⟨rfl,rfl⟩)
  have caps := caps_tail (l := emit (firstSlot .keep .keep))
    (w := emit (secondSlot .keep .keep true) ++ (emit (thirdSlot true) ++ []))
    (caps_word .keep .keep true)
  rw [force_slot on (l := []) (caps_tail (l := emit (secondSlot .keep .keep true)) caps) fz, empty_iff]
  have pl : full (thirdSlot true) (mid2 m true 0 0) (m+2) blank :=
    combine (still_plan m) (still_plan m) (act_plan m) (drain_plan m) (drain_plan m)
  constructor
  · rintro ⟨o,h⟩
    have f := valid_end m c hc o.2.2.2.2.2.1.2.2.2.1
    have g := valid_end m d hd o.2.2.2.2.2.1.2.2.2.2
    subst c d
    exact ⟨rfl,rfl,pl.2.symm.trans h⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact pl

end RC3
