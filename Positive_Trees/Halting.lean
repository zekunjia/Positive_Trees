module

public import Positive_Trees.PABinary

@[expose] public section

namespace Positive_Trees

open Denumerable Encodable Nat.Partrec Nat.Partrec.Code

/-- Characteristic function of the diagonal halting set. -/
noncomputable def halting : RealCode := by
  classical
  exact fun e => decide ((eval (ofNat Code e) e).Dom)

theorem halting_iff (e : ℕ) : halting e = true ↔ (eval (ofNat Code e) e).Dom := by
  simp only [halting, decide_eq_true_eq]

private theorem delayed_index {b : ℕ → ℕ → Bool} (hb : Computable₂ b)
    {f : ℕ → ℕ → ℕ} (hf : Computable₂ f) :
    ∃ p : ℕ → ℕ, Primrec p ∧ ∀ j x,
      eval (ofNat Code (p j)) x = (Nat.rfind (b j)).map (f x) := by
  have hw : Partrec (fun n : ℕ => Nat.rfind (b n.unpair.1)) :=
    Partrec.rfind (hb.comp ((Primrec.fst.comp Primrec.unpair).to_comp.comp .fst) .snd).partrec
  have hr : Computable₂ (fun n : ℕ => f n.unpair.2) :=
    hf.comp ((Primrec.snd.comp Primrec.unpair).to_comp.comp .fst) .snd
  obtain ⟨c, hc⟩ := exists_code.mp (Partrec.nat_iff.mp (hw.map hr))
  refine ⟨fun j => encode (curry c j), Primrec.encode.comp (primrec₂_curry.comp (.const c) .id),
    fun j x => ?_⟩
  simp only [ofNat_encode, eval_curry, hc, Nat.unpair_pair]

theorem computes_of_ce {O : Tapes} (hk : computes O halting) {z : RealCode}
    {b : ℕ → ℕ → Bool} (hb : Computable₂ b) (hz : ∀ j, z j = true ↔ ∃ n, b j n = true) :
    computes O z := by
  obtain ⟨p, hp, he⟩ := delayed_index hb (f := fun _ t => t) Computable.snd
  have heq (j) : z j = halting (p j) := by
    apply Bool.eq_iff_iff.mpr
    rw [hz, halting_iff, he]
    change (∃ n, b j n = true) ↔ (Nat.rfind (b j)).Dom
    rw [Nat.rfind_dom]
    exact ⟨fun ⟨n, h⟩ => ⟨n, ⟨trivial, h⟩, fun _ => trivial⟩,
      fun ⟨n, h, _⟩ => ⟨n, h.2⟩⟩
  have hk' : Total O (fun j => (halting j).toNat) := hk
  apply Nat.RecursiveIn.of_eq (hk'.comp (.prim hp))
  intro j
  simp only [tape, heq]

private def seen (j t : ℕ) : Bool :=
  decide (evaln t (ofNat Code j) j ≠ Option.none)

private theorem seen_prim : Primrec₂ seen :=
  (Primrec.eq.comp (primrec_evaln.comp
    ((Primrec.snd.pair ((Primrec.ofNat Code).comp .fst)).pair .fst))
      (.const Option.none)).not.decide

/-- A computable array must agree with the ordinary diagonal somewhere beyond
any time bound computed by an oracle that does not compute the halting set. -/
theorem late_hit {O : Tapes} (hn : ¬computes O halting)
    {f : ℕ → ℕ → ℕ} (hf : Computable₂ f) {s : ℕ → ℕ} (hs : Total O s) :
    ∃ e t, s e ≤ t ∧ f e t ∈ eval (ofNat Code e) e := by
  by_contra h
  obtain ⟨p, hp, he⟩ := delayed_index seen_prim.to_comp hf
  have heq (j) : halting j = seen j (s (p j)) := by
    apply Bool.eq_iff_iff.mpr
    rw [halting_iff, seen, decide_eq_true_eq, Option.ne_none_iff_exists']
    constructor
    · intro hj
      obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hj
      obtain ⟨n, hnv⟩ := evaln_complete.mp hv
      have ht : seen j n = true := by
        rw [seen, decide_eq_true_eq, Option.ne_none_iff_exists']
        exact ⟨v, hnv⟩
      obtain ⟨t, ht, _⟩ := Nat.rfind_min' ht
      have lt : t < s (p j) := by
        by_contra! hle
        apply h
        refine ⟨p j, t, hle, ?_⟩
        rw [he]
        exact Part.mem_map _ ht
      have hs' : seen j t = true := (Nat.rfind_spec ht).2
      rw [seen, decide_eq_true_eq, Option.ne_none_iff_exists'] at hs'
      obtain ⟨w, hw⟩ := hs'
      exact ⟨w, evaln_mono lt.le (x := w) hw⟩
    · rintro ⟨v, hv⟩
      exact (evaln_sound (x := v) hv).1
  apply hn
  have ht : Primrec (fun n : ℕ => (seen n.unpair.1 n.unpair.2).toNat) :=
    (Primrec.dom_bool Bool.toNat).comp (seen_prim.comp
      (Primrec.fst.comp .unpair) (Primrec.snd.comp .unpair))
  apply Nat.RecursiveIn.of_eq
    ((Total.prim ht).comp ((Total.prim .id).pair (hs.comp (.prim hp))))
  intro j
  simp only [tape, heq, Nat.unpair_pair, id_eq]

theorem pa_of_halting {O : Tapes} (hk : computes O halting) : PADegree O := by
  classical
  let z : RealCode := fun j => decide (0 ∈ eval (ofNat Code j) j)
  have hb : Computable₂ (fun j n => decide (evaln n (ofNat Code j) j = some 0)) :=
    (Primrec.eq.comp (primrec_evaln.comp
      ((Primrec.snd.pair ((Primrec.ofNat Code).comp .fst)).pair .fst))
        (.const (some 0))).decide.to_comp
  have hz : computes O z := computes_of_ce hk hb fun j => by
    simp only [z, decide_eq_true_eq, evaln_complete, Option.mem_def]
  refine (pa_iff_binary_dnc O).mpr ⟨fun e => (z e).toNat, hz, ?_, ?_⟩
  · intro e
    exact (show ∀ b : Bool, b.toNat < 2 by decide) (z e)
  · intro e
    by_cases h : 0 ∈ eval (ofNat Code e) e
    · simp only [z, h, decide_true, Bool.toNat_true]
      exact fun h' => Nat.zero_ne_one (Part.mem_unique h h')
    · simp [z, h]

theorem halting_not_computable : ¬computes ∅ halting := by
  intro hk
  obtain ⟨f, hf, hd⟩ := (pa_iff_binary_dnc ∅).mp (pa_of_halting hk)
  have hp := Nat.RecursiveIn.partrec_of_oracle (fun _ h => False.elim h) hf
  obtain ⟨c, hc⟩ := exists_code.mp hp
  apply hd.2 (encode c)
  rw [ofNat_encode, hc]
  exact Part.mem_some _

end Positive_Trees
