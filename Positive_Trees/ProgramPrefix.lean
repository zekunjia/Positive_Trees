module

public import Positive_Trees.Canonical
public import Positive_Trees.ArrayRank

@[expose] public section

namespace Positive_Trees.Packet.Program

open Encodable List

variable {O : Tapes}

/-- Recover the unique binary real of a characteristic-function tape. -/
noncomputable def oldBits (g : O) : RealCode := by
  classical
  exact fun i => decide (1 ∈ g.val i)

theorem tape_oldBits (hr : RealTapes O) (g : O) : tape (oldBits g) = g.val := by
  obtain ⟨x, hx⟩ := hr g g.property
  have eq : oldBits g = x := by
    funext i
    simp only [oldBits, ← hx, tape, Part.mem_some_iff]
    cases x i <;> simp
  exact (congrArg tape eq).trans hx

/-- One finite old-oracle parameter per stage. The pairing structure follows
the program syntax; no effective enumeration of the oracle set is needed. -/
noncomputable def snapshot : Program O → ℕ → ℕ
  | .old g, r => encode (seg (oldBits g) r)
  | .pair f h, r | .comp f h, r | .prec f h, r => Nat.pair (snapshot f r) (snapshot h r)
  | .rfind f, r => snapshot f r
  | _, _ => 0

theorem snapshot_total (hr : RealTapes O) (e : Program O) : Total O e.snapshot := by
  induction e with
  | zero | succ | left | right | fresh => exact Total.const 0
  | old g =>
    have hg : computes O (oldBits g) := by
      rw [computes, tape_oldBits hr]
      exact .oracle _ g.property
    exact ArrayCheck.read_segment hg
  | pair f h hf hh | comp f h hf hh | prec f h hf hh => exact hf.pair hh
  | rfind f hf => exact hf

/-- A certified least zero: `none` at any earlier argument invalidates it. -/
def firstZero (f : ℕ → Option ℕ) (j : ℕ) : Prop :=
  f j = some 0 ∧ ∀ i ∈ List.range j, (f i).getD 0 ≠ 0

instance (f : ℕ → Option ℕ) : DecidablePred (firstZero f) := by
  intro j
  unfold firstZero
  infer_instance

def scan (f : ℕ → Option ℕ) (r : ℕ) : Option ℕ :=
  let j := Nat.findGreatest (firstZero f) r
  if firstZero f j then some j else none

theorem scan_eq {f : ℕ → Option ℕ} {r j : ℕ} :
    scan f r = some j ↔ j ≤ r ∧ firstZero f j := by
  unfold scan
  dsimp only
  constructor
  · split
    next h => rintro he; cases he; exact ⟨Nat.findGreatest_le _, h⟩
    next => simp
  · rintro ⟨hle, h⟩
    have hit := Nat.findGreatest_spec hle h
    have eq := Nat.le_findGreatest hle h
    have rev : Nat.findGreatest (firstZero f) r ≤ j := by
      by_contra! lt
      exact hit.2 _ (List.mem_range.mpr lt) (by simp [h.1])
    rw [ite_eq_left hit, Nat.le_antisymm rev eq]

theorem scan_prim {α : Type} [Primcodable α] {f : α → ℕ → Option ℕ} {r : α → ℕ}
    (hf : Primrec₂ f) (hr : Primrec r) :
    Primrec (fun x => scan (f x) (r x)) := by
  have earlier : PrimrecRel (fun i (x : α) => (f x i).getD 0 ≠ 0) :=
    (Primrec.eq.comp (Primrec.option_getD.comp (hf.comp .snd .fst) (.const 0))
      (.const 0)).not
  have hit : PrimrecRel (fun x : α => firstZero (f x)) :=
    (Primrec.eq.comp (hf.comp .fst .snd) (.const (some 0))).and
      (earlier.forall_mem_list.comp (Primrec.list_range.comp .snd) .fst)
  have idx := Primrec.nat_findGreatest hr hit
  exact Primrec.ite (hit.comp .id idx) (Primrec.option_some.comp idx) (.const none)

/-- Primitive recursion with a possibly undefined value at every step. -/
def loop (v : Option ℕ) (step : ℕ → ℕ → Option ℕ) (n : ℕ) : Option ℕ :=
  n.rec (motive := fun _ => Option ℕ) v (fun i prev => prev.bind (step i))

/-- Evaluate by syntax. The only unbounded search instruction is replaced
by `scan` through `r`; an unavailable oracle bit always returns `none`. -/
def evalPrefix : Program O → ℕ → Word → ℕ → ℕ → Option ℕ
  | .zero, _, _, _, _ => some 0
  | .succ, _, _, _, a => some (a+1)
  | .left, _, _, _, a => some a.unpair.1
  | .right, _, _, _, a => some a.unpair.2
  | .old _, o, _, _, a => (((decode o : Option Word).getD [])[a]?).map Bool.toNat
  | .fresh, _, w, _, a => w[a]?.map Bool.toNat
  | .pair f h, o, w, r, a =>
      (evalPrefix f o.unpair.1 w r a).bind fun i =>
        (evalPrefix h o.unpair.2 w r a).map (Nat.pair i)
  | .comp f h, o, w, r, a =>
      (evalPrefix h o.unpair.2 w r a).bind (evalPrefix f o.unpair.1 w r)
  | .prec f h, o, w, r, a =>
      loop (evalPrefix f o.unpair.1 w r a.unpair.1)
        (fun i v => evalPrefix h o.unpair.2 w r (Nat.pair a.unpair.1 (Nat.pair i v))) a.unpair.2
  | .rfind f, o, w, r, a => scan (fun i => evalPrefix f o w r (Nat.pair a i)) r

/-- Primitive recursiveness with arbitrary primitive recursive parameters.
This form allows the check to be nested inside bounded finite searches. -/
theorem evalPrefix_prim (e : Program O) :
    ∀ {α : Type} [Primcodable α] {o : α → ℕ} {w : α → Word} {r a : α → ℕ},
      Primrec o → Primrec w → Primrec r → Primrec a →
        Primrec (fun x => evalPrefix e (o x) (w x) (r x) (a x)) := by
  induction e <;> intro α inst o w r a ho hw hr ha
  case zero => exact .const (some 0)
  case succ => exact Primrec.option_some.comp (Primrec.succ.comp ha)
  case left => exact Primrec.option_some.comp (Primrec.fst.comp (Primrec.unpair.comp ha))
  case right => exact Primrec.option_some.comp (Primrec.snd.comp (Primrec.unpair.comp ha))
  case old g =>
    have word : Primrec fun x => (decode (o x) : Option Word).getD [] :=
      Primrec.option_getD.comp (Primrec.decode.comp ho) (.const [])
    exact (Primrec.option_map₁ (Primrec.dom_bool Bool.toNat)).comp
      (Primrec.list_getElem?.comp word ha)
  case fresh =>
    exact (Primrec.option_map₁ (Primrec.dom_bool Bool.toNat)).comp
      (Primrec.list_getElem?.comp hw ha)
  case pair f h hf hh =>
    let F := fun (x : α) (i : ℕ) =>
      (evalPrefix h (o x).unpair.2 (w x) (r x) (a x)).map (Nat.pair i)
    have Fpr : Primrec₂ F := by
      have pr : Primrec (fun p : α × ℕ =>
          evalPrefix h (o p.1).unpair.2 (w p.1) (r p.1) (a p.1)) :=
        (hh (Primrec.snd.comp (Primrec.unpair.comp ho)) hw hr ha).comp .fst
      exact (Primrec.option_map (g := fun p j => Nat.pair p.2 j) pr
        (Primrec₂.natPair.comp (Primrec.snd.comp .fst) .snd)).to₂
    exact Primrec.option_bind (hf (Primrec.fst.comp (Primrec.unpair.comp ho)) hw hr ha) Fpr
  case comp f h hf hh =>
    have Fpr : Primrec₂ (fun (x : α) (i : ℕ) =>
        evalPrefix f (o x).unpair.1 (w x) (r x) i) :=
      hf ((Primrec.fst.comp (Primrec.unpair.comp ho)).comp .fst)
        (hw.comp .fst) (hr.comp .fst) Primrec.snd
    exact Primrec.option_bind (hh (Primrec.snd.comp (Primrec.unpair.comp ho)) hw hr ha) Fpr
  case prec f h hf hh =>
    let step (x : α) (u : ℕ × Option ℕ) :=
      u.2.bind fun v =>
        evalPrefix h (o x).unpair.2 (w x) (r x) (Nat.pair (a x).unpair.1 (Nat.pair u.1 v))
    have oright := Primrec.snd.comp (Primrec.unpair.comp ho)
    have aleft := Primrec.fst.comp (Primrec.unpair.comp ha)
    have stepPr : Primrec₂ step := by
      have sub : Primrec₂ (fun (p : α × ℕ × Option ℕ) (v : ℕ) =>
          evalPrefix h (o p.1).unpair.2 (w p.1) (r p.1)
            (Nat.pair (a p.1).unpair.1 (Nat.pair p.2.1 v))) :=
        hh (oright.comp (Primrec.fst.comp .fst)) (hw.comp (Primrec.fst.comp .fst))
          (hr.comp (Primrec.fst.comp .fst))
          (Primrec₂.natPair.comp (aleft.comp (Primrec.fst.comp .fst))
            (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.snd.comp .fst)) .snd))
      exact (Primrec.option_bind (Primrec.snd.comp .snd) sub).to₂
    exact Primrec.nat_rec' (Primrec.snd.comp (Primrec.unpair.comp ha))
      (hf (Primrec.fst.comp (Primrec.unpair.comp ho)) hw hr aleft) stepPr
  case rfind f hf =>
    have sub : Primrec₂ (fun (x : α) (i : ℕ) =>
        evalPrefix f (o x) (w x) (r x) (Nat.pair (a x) i)) :=
      hf (ho.comp .fst) (hw.comp .fst) (hr.comp .fst)
        (Primrec₂.natPair.comp (ha.comp .fst) .snd)
    exact scan_prim sub hr

/-- Bounded witness search for a report on the indicated trace. -/
def reportsPrefix (e : Program O) (o : ℕ) (w : Word) (r : ℕ) (a : Small.Trace) : Prop :=
  ∃ i ∈ List.range r, evalPrefix e o w r (encode (a, i)) = some 1

theorem reportsPrefix_prim (e : Program O) {α : Type} [Primcodable α]
    {o : α → ℕ} {w : α → Word} {r : α → ℕ} {a : α → Small.Trace}
    (ho : Primrec o) (hw : Primrec w) (hr : Primrec r) (ha : Primrec a) :
    PrimrecPred fun x => e.reportsPrefix (o x) (w x) (r x) (a x) := by
  have body : PrimrecRel (fun (i : ℕ) (x : α) =>
      e.evalPrefix (o x) (w x) (r x) (encode (a x, i)) = some 1) :=
    Primrec.eq.comp (e.evalPrefix_prim (α := ℕ × α) (ho.comp .snd) (hw.comp .snd)
      (hr.comp .snd) (Primrec.encode.comp ((ha.comp .snd).pair .fst))) (.const (some 1))
  exact body.exists_mem_list.comp (Primrec.list_range.comp hr) .id

private structure Sim (G : RealCode) {α : Type} (p : Part α)
    (u : ℕ → Word → Option α) : Prop where
  mono : ∀ {r s : ℕ} {w z : Word} {y}, r ≤ s → w <+: z →
    u r w = some y → u s z = some y
  sound : ∀ {r : ℕ} {w : Word} {y}, w = seg G w.length → u r w = some y → y ∈ p
  complete : ∀ y, y ∈ p → ∃ r, u r (seg G r) = some y

namespace Sim

variable {G : RealCode} {α β : Type} {p : Part α} {u : ℕ → Word → Option α}

private theorem const (v : α) : Sim G (Part.some v) (fun _ _ => some v) :=
  ⟨fun _ _ h => h, fun _ h => Part.mem_some_iff.mpr (Option.some.inj h).symm,
    fun y hy => ⟨0, by rw [Part.mem_some_iff.mp hy]⟩⟩

private theorem map (s : Sim G p u) (f : α → β) :
    Sim G (f <$> p) (fun r w => (u r w).map f) := by
  constructor
  · intro r t w z y le pref eq
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp eq
    exact Option.map_eq_some_iff.mpr ⟨x, s.mono le pref hx, rfl⟩
  · intro r w y pref eq
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp eq
    exact Part.mem_map f (s.sound pref hx)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := (Part.mem_map_iff f).mp hy
    obtain ⟨r, hr⟩ := s.complete x hx
    exact ⟨r, Option.map_eq_some_iff.mpr ⟨x, hr, rfl⟩⟩

private theorem bind (s : Sim G p u) {f : α → Part β} {v : ℕ → Word → α → Option β}
    (h : ∀ x, Sim G (f x) (fun r w => v r w x)) :
    Sim G (p >>= f) (fun r w => (u r w).bind (v r w)) := by
  constructor
  · intro r t w z y le pref eq
    obtain ⟨x, hx, hy⟩ := Option.bind_eq_some_iff.mp eq
    exact Option.bind_eq_some_iff.mpr ⟨x, s.mono le pref hx, (h x).mono le pref hy⟩
  · intro r w y pref eq
    obtain ⟨x, hx, hy⟩ := Option.bind_eq_some_iff.mp eq
    exact Part.mem_bind (s.sound pref hx) ((h x).sound pref hy)
  · intro y hy
    obtain ⟨x, hx, he⟩ := Part.mem_bind_iff.mp hy
    obtain ⟨r, hr⟩ := s.complete x hx
    obtain ⟨t, ht⟩ := (h x).complete y he
    refine ⟨max r t, Option.bind_eq_some_iff.mpr ⟨x, ?_, ?_⟩⟩
    · exact s.mono (le_max_left _ _) (seg_mono G (le_max_left _ _)) hr
    · exact (h x).mono (le_max_right _ _) (seg_mono G (le_max_right _ _)) ht

end Sim

private theorem nonzero_iff {v : Option ℕ} :
    v.getD 0 ≠ 0 ↔ ∃ z, v = some z ∧ z ≠ 0 := by
  cases v <;> simp

private theorem Sim.rfind {G : RealCode} {f : ℕ → Part ℕ}
    {v : ℕ → Word → ℕ → Option ℕ}
    (h : ∀ i, Sim G (f i) (fun r w => v r w i)) :
    Sim G (Nat.rfind fun i => (fun k => decide (k = 0)) <$> f i)
      (fun r w => scan (v r w) r) := by
  constructor
  · intro r s w z y le pref eq
    obtain ⟨hy, hz, prev⟩ := scan_eq.mp eq
    refine scan_eq.mpr ⟨hy.trans le, (h y).mono le pref hz, fun i hi => ?_⟩
    obtain ⟨m, hm, ne⟩ := nonzero_iff.mp (prev i hi)
    exact nonzero_iff.mpr ⟨m, (h i).mono le pref hm, ne⟩
  · intro r w y hw eq
    obtain ⟨_, hz, prev⟩ := scan_eq.mp eq
    refine Nat.mem_rfind.mpr ⟨(Part.mem_map_iff _).mpr ⟨0, (h y).sound hw hz, rfl⟩, ?_⟩
    intro i hi
    obtain ⟨m, hm, ne⟩ := nonzero_iff.mp (prev i (List.mem_range.mpr hi))
    exact (Part.mem_map_iff _).mpr ⟨m, (h i).sound hw hm, by simp [ne]⟩
  · intro y hy
    obtain ⟨k, hk, he⟩ := (Part.mem_map_iff _).mp (Nat.rfind_spec hy)
    have eq : k = 0 := of_decide_eq_true he
    subst k
    obtain ⟨r, hr⟩ := (h y).complete _ hk
    have prev (i : Fin y) : ∃ s, (v s (seg G s) i.val).getD 0 ≠ 0 := by
      obtain ⟨m, hm, ne⟩ := (Part.mem_map_iff _).mp (Nat.rfind_min hy i.isLt)
      obtain ⟨s, hs⟩ := (h i.val).complete m hm
      exact ⟨s, nonzero_iff.mpr ⟨m, hs, of_decide_eq_false ne⟩⟩
    choose cut hcut using prev
    let t := max (max y r) (Finset.univ.sup cut)
    have lr : r ≤ t := (le_max_right _ _).trans (le_max_left _ _)
    refine ⟨t, scan_eq.mpr ⟨(le_max_left _ _).trans (le_max_left _ _),
      (h y).mono lr (seg_mono G lr) hr, fun i hi => ?_⟩⟩
    let j : Fin y := ⟨i, List.mem_range.mp hi⟩
    have lj : cut j ≤ t := (Finset.le_sup (f := cut) (Finset.mem_univ j)).trans (le_max_right _ _)
    obtain ⟨m, hm, ne⟩ := nonzero_iff.mp (hcut j)
    exact nonzero_iff.mpr ⟨m, (h i).mono lj (seg_mono G lj) hm, ne⟩

private theorem Sim.fresh {G : RealCode} (a : ℕ) :
    Sim G (tape G a) (fun _ w => w[a]?.map Bool.toNat) := by
  constructor
  · intro r s w z y _ pref eq
    by_cases lt : a < w.length
    · rw [List.prefix_iff_getElem?.mp pref _ lt]
      rwa [List.getElem?_eq_getElem lt] at eq
    · simp [List.getElem?_eq_none (by omega : w.length ≤ a)] at eq
  · intro r w y hw eq
    rw [hw] at eq
    by_cases lt : a < w.length
    · have ha : a < (seg G w.length).length := by simpa using lt
      rw [List.getElem?_eq_getElem ha, Option.map_some, seg_get lt] at eq
      exact Part.mem_some_iff.mpr (Option.some.inj eq).symm
    · simp [List.getElem?_eq_none (by simp; omega : (seg G w.length).length ≤ a)] at eq
  · intro y hy
    have eq : y = (G a).toNat := Part.mem_some_iff.mp hy
    have ha : a < (seg G (a+1)).length := by simp
    exact ⟨a+1, by rw [List.getElem?_eq_getElem ha, Option.map_some,
      seg_get (Nat.lt_succ_self _), eq]⟩

private theorem Sim.fixed {G : RealCode} (x : RealCode) (a : ℕ) :
    Sim G (tape x a) (fun r _ => (seg x r)[a]?.map Bool.toNat) := by
  constructor
  · intro r s w z y le _ eq
    exact (Sim.fresh (G := x) a).mono le (seg_mono x le) eq
  · intro r w y _ eq
    exact (Sim.fresh (G := x) a).sound (r := r) (w := seg x r) (by simp) eq
  · intro y hy
    exact (Sim.fresh (G := x) a).complete y hy

private theorem sim_eval (hr : RealTapes O) (e : Program O) (G : RealCode) (a : ℕ) :
    Sim G (run G e a) (fun r w => evalPrefix e (snapshot e r) w r a) := by
  induction e generalizing a with
  | zero => exact Sim.const 0
  | succ => exact Sim.const (a+1)
  | left => exact Sim.const a.unpair.1
  | right => exact Sim.const a.unpair.2
  | fresh => exact Sim.fresh a
  | old g =>
    simp only [run, evalPrefix, snapshot, encodek, Option.getD_some]
    rw [← tape_oldBits hr g]
    exact Sim.fixed _ _
  | pair f h hf hh =>
    simp only [run, evalPrefix, snapshot, Nat.unpair_pair]
    exact (hf a).bind (f := fun i => Nat.pair i <$> run G h a)
      (v := fun r w i => (evalPrefix h (snapshot h r) w r a).map (Nat.pair i))
      (fun i => (hh a).map _)
  | comp f h hf hh =>
    simp only [run, evalPrefix, snapshot, Nat.unpair_pair]
    exact (hh a).bind (f := run G f) (v := fun r w => evalPrefix f (snapshot f r) w r) hf
  | prec f h hf hh =>
    simp only [run, evalPrefix, snapshot, Nat.unpair_pair, loop]
    cases a.unpair with
    | mk b n =>
      induction n with
      | zero => exact hf b
      | succ n ih =>
        exact ih.bind (f := fun i => run G h (Nat.pair b (Nat.pair n i)))
          (v := fun r w i => evalPrefix h (snapshot h r) w r (Nat.pair b (Nat.pair n i)))
          (fun _ => hh _)
  | rfind f hf =>
    exact Sim.rfind (f := fun i => run G f (Nat.pair a i))
      (v := fun r w i => evalPrefix f (snapshot f r) w r (Nat.pair a i)) (fun _ => hf _)

section Correctness

variable (hr : RealTapes O) {e : Program O} {r s i y : ℕ} {w z : Word}
  {G : RealCode} {a : Small.Trace}
include hr

theorem evalPrefix_mono (le : r ≤ s) (pref : w <+: z)
    (h : e.evalPrefix (e.snapshot r) w r i = some y) :
    e.evalPrefix (e.snapshot s) z s i = some y :=
  (sim_eval hr e (fun _ => false) i).mono le pref h

theorem evalPrefix_sound (hw : seg G w.length = w)
    (h : e.evalPrefix (e.snapshot r) w r i = some y) : y ∈ run G e i :=
  (sim_eval hr e G i).sound hw.symm h

theorem run_prefix_iff (e : Program O) (G : RealCode) (i y : ℕ) :
    y ∈ run G e i ↔ ∃ r, e.evalPrefix (e.snapshot r) (seg G r) r i = some y := by
  refine ⟨(sim_eval hr e G i).complete y, ?_⟩
  rintro ⟨r, h⟩
  exact evalPrefix_sound hr (by simp : seg G (seg G r).length = seg G r) h

theorem reportsPrefix_mono (le : r ≤ s) (pref : w <+: z)
    (h : e.reportsPrefix (e.snapshot r) w r a) :
    e.reportsPrefix (e.snapshot s) z s a := by
  obtain ⟨i, hi, hit⟩ := h
  exact ⟨i, List.mem_range.mpr ((List.mem_range.mp hi).trans_le le),
    evalPrefix_mono hr le pref hit⟩

/-- A positive certificate works on every infinite extension. -/
theorem reportsPrefix_sound (hw : seg G w.length = w)
    (h : e.reportsPrefix (e.snapshot r) w r a) : e.reports G a := by
  obtain ⟨i, _, hi⟩ := h
  exact ⟨i, evalPrefix_sound hr hw hi⟩

/-- Reports are effectively open in the new tape, relative to the old tapes. -/
theorem reports_prefix_iff (e : Program O) (G : RealCode) (a : Small.Trace) :
    e.reports G a ↔ ∃ r, e.reportsPrefix (e.snapshot r) (seg G r) r a := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨r, hit⟩ := (run_prefix_iff hr e G _ _).mp hi
    refine ⟨max r (i+1), i, List.mem_range.mpr (by omega), ?_⟩
    exact evalPrefix_mono hr (le_max_left _ _) (seg_mono G (le_max_left _ _)) hit
  · rintro ⟨r, h⟩
    exact reportsPrefix_sound hr (by simp : seg G (seg G r).length = seg G r) h

end Correctness

/-- A primitive recursive check on an input and the corresponding old
snapshot gives a total old-oracle computation, even when the snapshot
length varies computably with the input. -/
theorem check_total (hr : RealTapes O) (e : Program O) {r : ℕ → ℕ}
    (hs : Total O r) {p : ℕ → ℕ → Prop} [DecidableRel p] (hp : PrimrecRel p) :
    Total O (fun n => if p n (e.snapshot (r n)) then 1 else 0) := by
  let answer (v : ℕ) := if p v.unpair.1 v.unpair.2 then 1 else 0
  have ha : Primrec answer :=
    Primrec.ite (hp.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.snd.comp Primrec.unpair)) (.const 1) (.const 0)
  have program := (Total.prim ha).comp
    ((Total.prim Primrec.id).pair ((snapshot_total hr e).comp hs))
  simpa only [answer, Nat.unpair_pair, id] using program

instance (e : Program O) (o : ℕ) (w : Word) (r : ℕ) (a : Small.Trace) :
    Decidable (e.reportsPrefix o w r a) := by
  unfold reportsPrefix
  infer_instance

theorem reportsPrefix_total (hr : RealTapes O) (e : Program O)
    {w : ℕ → Word} {r : ℕ → ℕ} {a : ℕ → Small.Trace}
    (hw : Primrec w) (hs : Primrec r) (ha : Primrec a) :
    Total O (fun n => if e.reportsPrefix (e.snapshot (r n)) (w n) (r n) (a n)
      then 1 else 0) :=
  e.check_total hr (Total.prim hs)
    (p := fun n o => e.reportsPrefix o (w n) (r n) (a n))
    (e.reportsPrefix_prim .snd (hw.comp .fst) (hs.comp .fst) (ha.comp .fst))

end Positive_Trees.Packet.Program
