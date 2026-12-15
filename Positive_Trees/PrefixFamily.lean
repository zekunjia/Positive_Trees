module

public import Positive_Trees.ProgramPrefix
public import Positive_Trees.Translations

@[expose] public section

namespace Positive_Trees.Packet.Program

open Encodable List Small

variable {O : Tapes} {e : Program O} {G : RealCode} {V W : Set RealCode}
  {w z : Word} {n r : ℕ}

/-- Primitive recursive enumeration of all cells of a given level. -/
theorem words_prim : Primrec Density.words := by
  let step (_ : ℕ) (L : List Word) := L.map (false :: ·) ++ L.map (true :: ·)
  have hstep : Primrec₂ step := by
    have prepend (b : Bool) : Primrec (fun p : ℕ × List Word => p.2.map (b :: ·)) :=
      Primrec.list_map .snd (Primrec.list_cons.comp (.const b) .snd).to₂
    exact Primrec.list_append.comp (prepend false) (prepend true)
  apply (Primrec.nat_rec₁ ([[]] : List Word) hstep).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (step n) ih

theorem words_length (n : ℕ) : (Density.words n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Density.words, ih, Nat.pow_succ, Nat.mul_two]

theorem seg_take (x : RealCode) {m n : ℕ} (hm : m ≤ n) :
    (seg x n).take m = seg x m := by
  have hp := List.prefix_iff_eq_take.mp (seg_mono x hm)
  rw [seg_length] at hp
  exact hp.symm

theorem extend (w : Word) : ∃ x, seg x w.length = w := by
  refine ⟨fun i => w.getD i false, List.ext_getElem (seg_length _ _) ?_⟩
  intro i _ hi
  simp [seg, List.getD_eq_getElem?_getD]

theorem region_subset_iff (a b : Trace) :
    region a ⊆ region b ↔ ∀ v ∈ Density.words (a.1 + b.1),
      v.take a.1 ∈ a.2 → v.take b.1 ∈ b.2 := by
  constructor
  · intro sub v hv
    obtain ⟨x, hx⟩ := extend v
    rw [(Density.mem_words _ _).mp hv] at hx
    rw [← hx, seg_take x (Nat.le_add_right _ _), seg_take x (Nat.le_add_left _ _)]
    exact fun h => sub (show x ∈ region a from h)
  · intro h x hx
    have hm := h (seg x (a.1+b.1)) ((Density.mem_words _ _).mpr (seg_length _ _))
    rw [seg_take x (Nat.le_add_right _ _), seg_take x (Nat.le_add_left _ _)] at hm
    exact hm hx

theorem word_mem_prim : PrimrecRel (fun (ws : List Word) (s : Word) => s ∈ ws) :=
  Primrec.eq.exists_mem_list.of_eq (by simp)

theorem impl_prim {α : Type} [Primcodable α] {P Q : α → Prop}
    (hp : PrimrecPred P) (hq : PrimrecPred Q) :
    PrimrecPred (fun x => P x → Q x) :=
  (hp.not.or hq).of_eq (fun _ => by simp [imp_iff_not_or])

theorem region_subset_prim : PrimrecRel (fun a b => region a ⊆ region b) := by
  have one : PrimrecRel (fun v : Word => fun p : Trace × Trace =>
      v.take p.1.1 ∈ p.1.2 → v.take p.2.1 ∈ p.2.2) :=
    impl_prim
      (word_mem_prim.comp (Primrec.snd.comp (Primrec.fst.comp .snd))
        (Primrec.list_take.comp (Primrec.fst.comp (Primrec.fst.comp .snd)) .fst))
      (word_mem_prim.comp (Primrec.snd.comp (Primrec.snd.comp .snd))
        (Primrec.list_take.comp (Primrec.fst.comp (Primrec.snd.comp .snd)) .fst))
  exact (one.forall_mem_list.comp (words_prim.comp (Primrec.nat_add.comp
    (Primrec.fst.comp .fst) (Primrec.fst.comp .snd))) .id).primrecRel.of_eq
      (fun a b => (region_subset_iff a b).symm)

theorem uniform_prim : PrimrecPred uniform := by
  have one : PrimrecRel (fun v : Word => fun n : ℕ => v.length = n) :=
    Primrec.eq.comp (Primrec.list_length.comp .fst) .snd
  exact one.forall_mem_list.comp .snd .fst

/-- Positive report certificate for a cylinder of new tapes. -/
def box (e : Program O) (w : Word) (V : Set RealCode) : Prop :=
  ∃ a : Trace, uniform a ∧ region a ⊆ V ∧ ∃ r, e.reportsPrefix (e.snapshot r) w r a

theorem box_upward (sub : V ⊆ W) (h : e.box w V) : e.box w W := by
  obtain ⟨a, ha, hs, rep⟩ := h
  exact ⟨a, ha, hs.trans sub, rep⟩

theorem box_mono (hr : RealTapes O) (pref : w <+: z) (h : e.box w V) : e.box z V := by
  obtain ⟨a, ha, hs, r, rep⟩ := h
  exact ⟨a, ha, hs, r, reportsPrefix_mono hr le_rfl pref rep⟩

theorem box_sound (hr : RealTapes O) (hw : seg G w.length = w) (h : e.box w V) :
    e.canonical G V := by
  obtain ⟨a, ha, hs, r, rep⟩ := h
  exact ⟨a, ha, hs, reportsPrefix_sound hr hw rep⟩

theorem canonical_box_iff (hr : RealTapes O) (e : Program O) (G : RealCode)
    (V : Set RealCode) : e.canonical G V ↔ ∃ n, e.box (seg G n) V := by
  constructor
  · rintro ⟨a, ha, sub, rep⟩
    obtain ⟨r, h⟩ := (reports_prefix_iff hr e G a).mp rep
    exact ⟨r, a, ha, sub, r, h⟩
  · rintro ⟨n, h⟩
    exact box_sound hr (by simp : seg G (seg G n).length = seg G n) h

def traceAt (i : ℕ) : Trace := (decode i).getD (0, [])

theorem traceAt_prim : Primrec traceAt := Primrec.option_getD.comp .decode (.const _)

/-- The resource parameter bounds both the trace code and the reported
witness. Nothing about the presentation of an old oracle is needed. -/
def printsPrefix (e : Program O) (o : ℕ) (w : Word) (r : ℕ) (b : Trace) : Prop :=
  ∃ i ∈ List.range r, uniform (traceAt i) ∧ region (traceAt i) ⊆ region b ∧
    e.reportsPrefix o w r (traceAt i)

theorem printsPrefix_prim {α : Type} [Primcodable α] (e : Program O)
    {o : α → ℕ} {w : α → Word} {r : α → ℕ} {b : α → Trace}
    (ho : Primrec o) (hw : Primrec w) (hr : Primrec r) (hb : Primrec b) :
    PrimrecPred (fun x => e.printsPrefix (o x) (w x) (r x) (b x)) := by
  have one : PrimrecRel (fun i (x : α) =>
      uniform (traceAt i) ∧ region (traceAt i) ⊆ region (b x) ∧
        e.reportsPrefix (o x) (w x) (r x) (traceAt i)) :=
    (uniform_prim.comp (traceAt_prim.comp .fst)).and
      ((region_subset_prim.comp (traceAt_prim.comp .fst) (hb.comp .snd)).and
        (e.reportsPrefix_prim (ho.comp .snd) (hw.comp .snd)
          (hr.comp .snd) (traceAt_prim.comp .fst)))
  exact one.exists_mem_list.comp (Primrec.list_range.comp hr) .id

theorem printsPrefix_mono (hr : RealTapes O) {r s : ℕ} {b : Trace}
    (le : r ≤ s) (pref : w <+: z) (h : e.printsPrefix (e.snapshot r) w r b) :
    e.printsPrefix (e.snapshot s) z s b := by
  obtain ⟨i, hi, ha, hs, rep⟩ := h
  exact ⟨i, List.mem_range.mpr ((List.mem_range.mp hi).trans_le le), ha, hs,
    reportsPrefix_mono hr le pref rep⟩

theorem box_iff (hr : RealTapes O) (e : Program O) (w : Word) (b : Trace) :
    e.box w (region b) ↔ ∃ r, e.printsPrefix (e.snapshot r) w r b := by
  constructor
  · rintro ⟨a, ha, sub, r, rep⟩
    refine ⟨max r (encode a + 1), encode a, List.mem_range.mpr (by omega), ?_⟩
    rw [show traceAt (encode a) = a by simp [traceAt, encodek]]
    exact ⟨ha, sub, reportsPrefix_mono hr (le_max_left _ _) (prefix_refl w) rep⟩
  · rintro ⟨r, i, _, ha, sub, rep⟩
    exact ⟨traceAt i, ha, sub, r, rep⟩

/-- A common witness bound for a finite collection of persistent tests. -/
theorem uniform_stage {α : Type} (L : List α) (p : α → ℕ → Prop)
    (mono : ∀ x i j, i ≤ j → p x i → p x j)
    (ex : ∀ x ∈ L, ∃ i, p x i) : ∃ i, ∀ x ∈ L, p x i := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨i, hi⟩ := ex x mem_cons_self
    obtain ⟨j, hj⟩ := ih (fun y hy => ex y (mem_cons_of_mem _ hy))
    refine ⟨max i j, fun y hy => ?_⟩
    rcases mem_cons.mp hy with rfl | hm
    · exact mono _ _ _ (le_max_left _ _) hi
    · exact mono _ _ _ (le_max_right _ _) (hj _ hm)

/-- Compile a primitive recursive check with two external witnesses:
the tested level and the old-oracle snapshot length. -/
theorem enumerable_of_check (hr : RealTapes O) (e : Program O) (E : Family)
    (p : Trace → ℕ → ℕ → ℕ → Prop)
    (pr : ∀ {α : Type} [Primcodable α] {a : α → Trace} {n r o : α → ℕ},
      Primrec a → Primrec n → Primrec r → Primrec o →
        PrimrecPred (fun x => p (a x) (n x) (r x) (o x)))
    (spec : ∀ a, uniform a → (E (region a) ↔ ∃ n r, p a n r (e.snapshot r))) :
    enumerable O E := by
  classical
  let stage (i : ℕ) := (decodeTracePair i).2.unpair.2
  let query (i o : ℕ) := p (decodeTracePair i).1 (decodeTracePair i).2.unpair.1 (stage i) o
  have packed := Primrec.unpair.comp (Primrec.snd.comp decodeTracePair_prim)
  have st : Primrec stage := Primrec.snd.comp packed
  have hq : PrimrecRel query :=
    pr ((Primrec.fst.comp decodeTracePair_prim).comp .fst)
      ((Primrec.fst.comp packed).comp .fst) (st.comp .fst) .snd
  have prog := check_total hr e (Total.prim st) hq
  refine ⟨_, prog, fun a ha => ?_⟩
  rw [spec a ha]
  simp only [query, stage, decodeTracePair, encodek, Option.getD_some, Part.mem_some_iff]
  constructor
  · rintro ⟨n, r, h⟩
    exact ⟨Nat.pair n r, by simp [h]⟩
  · rintro ⟨i, hi⟩
    exact ⟨i.unpair.1, i.unpair.2, by split at hi <;> simp_all⟩

/-- Width as an ordinary list count, suitable for primitive recursive tests. -/
theorem width_filter (T : Tree) [DecidablePred T] (n : ℕ) :
    width T n = ((Density.words n).filter T).length := by
  rw [← card_levelWords, ← List.toFinset_card_of_nodup ((Density.nodup_words n).filter _)]
  congr 1
  ext w
  simp [mem_levelWords, Density.mem_words, and_comm]

/-- Strictly more than half a cylinder has a positive certificate at
a common finite level. The level counts bits *after* the prefix. -/
def majority (e : Program O) (σ : Word) : Family := fun V =>
  ∃ n, 2^n < 2 * width (fun w => e.box (σ ++ w) V) n

theorem majority_upward (e : Program O) (σ : Word) : upward (e.majority σ) := by
  rintro V W _ _ sub ⟨n, hn⟩
  refine ⟨n, hn.trans_le (Nat.mul_le_mul_left _ ?_)⟩
  rw [← card_levelWords, ← card_levelWords]
  apply Finset.card_le_card
  intro w hw
  obtain ⟨h, hl⟩ := mem_levelWords.mp hw
  exact mem_levelWords.mpr ⟨box_upward sub h, hl⟩

/-- The open event is the union of the finite levels used in `majority`. -/
theorem canonical_suffix_iff (hr : RealTapes O) (e : Program O) (σ : Word)
    (x : RealCode) (V : Set RealCode) :
    e.canonical (Translations.prepend σ x) V ↔ ∃ n, e.box (σ ++ seg x n) V := by
  rw [canonical_box_iff hr]
  constructor
  · rintro ⟨n, hn⟩
    have h := box_mono hr (seg_mono _ (Nat.le_add_left n σ.length)) hn
    rw [Translations.seg_prepend] at h
    exact ⟨n, h⟩
  · rintro ⟨n, hn⟩
    exact ⟨σ.length + n, by rw [Translations.seg_prepend]; exact hn⟩

private def halfTest (e : Program O) (σ : Word) (b : Trace) (n r o : ℕ) : Prop := by
  classical
  exact (Density.words n).length <
    2 * ((Density.words n).filter fun w => e.printsPrefix o (σ ++ w) r b).length

private theorem halfTest_prim (e : Program O) (σ : Word)
    {α : Type} [Primcodable α] {a : α → Trace} {n r o : α → ℕ}
    (ha : Primrec a) (hn : Primrec n) (hr : Primrec r) (ho : Primrec o) :
    PrimrecPred (fun x => halfTest e σ (a x) (n x) (r x) (o x)) := by
  classical
  have one : PrimrecRel (fun w (x : α) =>
      e.printsPrefix (o x) (σ ++ w) (r x) (a x)) :=
    e.printsPrefix_prim (ho.comp .snd) (Primrec.list_append.comp (.const σ) .fst)
      (hr.comp .snd) (ha.comp .snd)
  have levels := words_prim.comp hn
  exact Primrec.nat_lt.comp (Primrec.list_length.comp levels)
    (Primrec.nat_mul.comp (.const 2) (Primrec.list_length.comp
      (one.listFilter.comp levels .id)))

private theorem fixed_level (hr : RealTapes O) (e : Program O) (σ : Word)
    (b : Trace) (n : ℕ) :
    2^n < 2 * width (fun w => e.box (σ ++ w) (region b)) n ↔
      ∃ r, halfTest e σ b n r (e.snapshot r) := by
  classical
  let check (w : Word) (r : ℕ) := e.printsPrefix (e.snapshot r) (σ ++ w) r b
  let target (w : Word) := e.box (σ ++ w) (region b)
  have stages (w : Word) : target w ↔ ∃ r, check w r := box_iff hr _ _ _
  have mono (w : Word) (i j : ℕ) (le : i ≤ j) (h : target w → check w i) :
      target w → check w j :=
    fun hw => printsPrefix_mono hr le (prefix_refl _) (h hw)
  change 2 ^ n < 2 * width target n ↔ _
  rw [width_filter]
  constructor
  · intro good
    obtain ⟨r, all⟩ := uniform_stage (Density.words n) (fun w i => target w → check w i)
      mono (by
        intro w _
        by_cases hw : target w
        · obtain ⟨i, hi⟩ := (stages w).mp hw
          exact ⟨i, fun _ => hi⟩
        · exact ⟨0, fun h => (hw h).elim⟩)
    refine ⟨r, ?_⟩
    unfold halfTest
    rw [words_length]
    have eq : ((Density.words n).filter fun w => e.printsPrefix (e.snapshot r) (σ ++ w) r b)
        = (Density.words n).filter target := by
      apply List.filter_congr
      intro w hw
      exact decide_eq_decide.mpr ⟨fun h => (stages w).mpr ⟨r, h⟩, all w hw⟩
    rwa [eq]
  · rintro ⟨r, good⟩
    unfold halfTest at good
    rw [words_length] at good
    refine good.trans_le (Nat.mul_le_mul_left _ (List.Sublist.length_le ?_))
    refine List.sublist_filter_iff.mpr ⟨(Density.words n).filter (fun w => check w r),
      List.filter_sublist, Eq.symm ?_⟩
    apply List.filter_eq_self.mpr
    intro w hw
    exact decide_eq_true ((stages w).mpr ⟨r, of_decide_eq_true (List.mem_filter.mp hw).2⟩)

theorem majority_enumerable (hr : RealTapes O) (e : Program O) (σ : Word) :
    enumerable O (e.majority σ) :=
  enumerable_of_check hr e _ (halfTest e σ) (halfTest_prim e σ)
    (fun b _ => exists_congr (fixed_level hr e σ b))

end Positive_Trees.Packet.Program
