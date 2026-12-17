module

public import Positive_Trees.ProperInitial
public import Positive_Trees.SchedulePrescribed

@[expose] public section

namespace Positive_Trees.Schedule

open MeasureTheory Fair Packet.Program Positive_Trees.Small Encodable Nat.Partrec Nat.Partrec.Code

private def live (a : Code) (w : Word) (v : Word) (t : ℕ) :=
  evaln t a (encode v) ≠ some (encode false) ∧ (v <+: w ∨ w <+: v)

private theorem live_prim (a : Code) (w : Word) : PrimrecRel (live a w) := by
  have pref : PrimrecRel (fun u v : Word => u <+: v) := by
    refine (Primrec.eq.comp .fst
      (Primrec.list_take.comp (Primrec.list_length.comp .fst) .snd)).primrecRel.of_eq ?_
    exact fun _ _ => List.prefix_iff_eq_take.symm
  exact (Primrec.eq.comp (primrec_evaln.comp
    ((Primrec.snd.pair (.const a)).pair (Primrec.encode.comp .fst)))
    (.const (some (encode false)))).not.and
      ((pref.comp .fst (.const w)).or (pref.comp (.const w) .fst))

private def localTree (c : RealCode) (w : Word) : Tree :=
  fun v => unpack c v ∧ (v <+: w ∨ w <+: v)

private theorem local_closed {c : RealCode} (hc : Closed (unpack c)) (w : Word) :
    Closed (localTree c w) := by
  rintro u v p ⟨hv, h | h⟩
  · exact ⟨hc p hv, Or.inl (p.trans h)⟩
  · exact ⟨hc p hv, List.prefix_or_prefix_of_prefix p h⟩

private theorem small_levels {c : RealCode} {w : Word} (hc : Closed (unpack c))
    (hn : ¬ 0 < μ.real ({x | Path (unpack c) x} ∩ cylinder w)) (k : ℕ) :
    ∃ n, 2^(k+3) * width (localTree c w) n ≤ 2^n := by
  have sub : {x | Path (localTree c w) x} ⊆ {x | Path (unpack c) x} ∩ cylinder w := by
    intro x hx
    refine ⟨fun i => (hx i).1, ?_⟩
    rcases (hx w.length).2 with h | h
    · exact h.eq_of_length (seg_length _ _)
    · exact (h.eq_of_length (seg_length _ _).symm).symm
  by_contra! fail
  exact hn ((Fair.positive (local_closed hc w) ⟨k+3, fun n => (fail n).le⟩).trans_le
    (measureReal_mono sub))

private theorem small_cover {c : RealCode} {w : Word} (hc : Closed (unpack c))
    (hcomp : Computable c) (hn : ¬ 0 < μ.real ({x | Path (unpack c) x} ∩ cylinder w)) :
    ∃ f : ℕ → Trace, Computable f ∧ (∀ k, Valid k (f k)) ∧
      ∀ k x, Path (unpack c) x → x ∈ cylinder w → seg x (f k).1 ∈ (f k).2 := by
  classical
  obtain ⟨a, ha⟩ := exists_code.mp (Partrec.nat_iff.mp (Computable.encode_iff.mpr hcomp).partrec)
  have heval (v : Word) : eval a (encode v) = Part.some (encode (c (encode v))) := by rw [ha]; rfl
  have exactAt (v : Word) : localTree c w v ↔ ∀ t, live a w v t := by
    constructor
    · rintro ⟨hv, hp⟩ t
      refine ⟨fun h => ?_, hp⟩
      have he := evaln_sound h
      rw [heval, Part.mem_some_iff] at he
      exact Bool.false_ne_true ((encode_injective he).trans hv)
    · intro h
      refine ⟨?_, (h 0).2⟩
      by_contra hv
      have he : encode false ∈ eval a (encode v) := by
        rw [heval, Bool.eq_false_iff.mpr hv]
        exact Part.mem_some _
      obtain ⟨t, ht⟩ := evaln_complete.mp he
      exact (h t).1 ht
  let F (i : ℕ) : Trace := (i.unpair.1, (Density.words i.unpair.1).filter
    fun v => decide (live a w v i.unpair.2))
  have hF : Primrec F := by
    have n := Primrec.fst.comp Primrec.unpair
    exact n.pair ((live_prim a w).listFilter.comp (words_prim.comp n) (Primrec.snd.comp .unpair))
  have ex (k : ℕ) : ∃ i, Valid k (F i) := by
    obtain ⟨n, h⟩ := small_levels hc hn k
    obtain ⟨r, hr⟩ := uniform_stage (Density.words n)
      (fun v t => live a w v t → localTree c w v)
      (fun _ _ _ le h hv => h ⟨fun he => hv.1 (evaln_mono le he), hv.2⟩) (by
        intro v _
        by_cases hv : localTree c w v
        · exact ⟨0, fun _ => hv⟩
        · rw [exactAt v] at hv
          obtain ⟨t, ht⟩ := not_forall.mp hv
          exact ⟨t, fun h => (ht h).elim⟩)
    have eq : (Density.words n).filter (fun v => decide (live a w v r)) =
        (Density.words n).filter (localTree c w) := by
      exact List.filter_congr fun v hv =>
        decide_eq_decide.mpr ⟨hr v hv, fun h => (exactAt v).mp h r⟩
    refine ⟨Nat.pair n r, ?_⟩
    simp only [F, Nat.unpair_pair, Valid, eq, ← width_filter]
    exact ⟨fun v hv => (Density.mem_words _ _).mp (List.mem_filter.mp hv).1, h⟩
  refine ⟨fun k => F (Nat.find (ex k)), hF.to_comp.comp (Computable.find
    (valid_primrec.comp .fst (hF.comp .snd)).computablePred ex), fun k => Nat.find_spec (ex k), ?_⟩
  intro k x hx hxw
  apply List.mem_filter.mpr
  refine ⟨(Density.mem_words _ _).mpr (seg_length _ _),
    decide_eq_true ((exactAt _).mp ⟨hx _, ?_⟩ _)⟩
  rw [← show seg x w.length = w from hxw]
  exact List.prefix_or_prefix_of_prefix (seg_mono x (le_max_left _ _)) (seg_mono x (le_max_right _ _))

/-- Every occupied cylinder of a computable tree has positive path
measure if its occupant has bounded prefix-free deficiency. -/
theorem support_of_deficiency {M : Deficiency.Machine} (hm : Deficiency.Optimal M)
    {c : RealCode} (hc : Closed (unpack c)) (hcomp : Computable c)
    {x : RealCode} (hx : Path (unpack c) x) {i : ℕ} (hd : Path (Deficiency.tree M i) x)
    (n : ℕ) : 0 < μ.real ({z | Path (unpack c) z} ∩ cylinder (seg x n)) := by
  by_contra hn
  obtain ⟨f, hf, hv, cover⟩ := small_cover hc hcomp hn
  obtain ⟨k, hk⟩ := Deficiency.avoid hm i hf hv
  exact hk x hd (cover k x hx (mem_seg.mpr rfl))

/-- Scheduled preservation with prescribed data in a computable tree of
bounded deficiency. Local support is a consequence, not an extra hypothesis. -/
theorem prescribed_of_deficiency {M : Deficiency.Machine} (hm : Deficiency.Optimal M)
    {c : RealCode} (hc : Closed (unpack c)) (hcomp : Computable c)
    {m : ℕ} (hd : ∀ x, Path (unpack c) x → Path (Deficiency.tree M m) x)
    {O : ℕ → Tapes} {S C : ℕ → Tree} {d : ℕ → ℕ} {b : ℕ} {τ : Word}
    (ho : ∀ i, (O i).Finite) (hr : ∀ i, Packet.RealTapes (O i))
    (hi : ∀ i, Packet.invariant (S i) (d i) (O i)) (hb : 1 ≤ b)
    (split : ∀ x, Path (unpack c) x → ∀ i, ∃ y, Path (unpack c) y ∧ departs b i y x)
    (hw : ∃ g y, seg g τ.length = τ ∧ Scheduled (unpack c) g y (Comb.schedule b))
    (cc : ∀ k, Closed (C k)) (cp : ∀ k, Positive (C k)) :
    ∃ G Y h, seg G τ.length = τ ∧ Scheduled (unpack c) G Y (Comb.schedule b) ∧
      Path (unpack c) Y ∧
      (∀ i, Packet.invariant (S i) (d i + 1) (insert (tape G) (O i))) ∧
      ∀ k, ∃ v, ∀ j, Path (C k) (Translations.prepend v (row G (h+j))) :=
  prescribed ho hr hi hb hc (fun x hx => support_of_deficiency hm hc hcomp hx (hd x hx))
    split hw cc cp

end Positive_Trees.Schedule
