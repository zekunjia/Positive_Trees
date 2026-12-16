module

public import Positive_Trees.SharpBoxes
public import Positive_Trees.TableStage

@[expose] public section

namespace Positive_Trees.Sharp

open Packet.Program Denumerable Encodable Nat.Partrec Nat.Partrec.Code

abbrev Programs := List (Packet.Program ∅)

def raw (v : Cell) : Word := blockList
  (fun k => (v.getD k.unpair.1 []).getD k.unpair.2 false) v.length

private theorem raw_prim : Primrec raw :=
  Primrec.list_map (Primrec.list_range.comp Primrec.list_length)
    ((Primrec.list_getD false).comp
      ((Primrec.list_getD []).comp .fst (Primrec.fst.comp (Primrec.unpair.comp .snd)))
      (Primrec.snd.comp (Primrec.unpair.comp .snd))).to₂

def presents (a : Code) (c : ℕ → RealCode) : Prop :=
  ∀ j k, eval a (Nat.pair j k) = Part.some (encode (c j k))

theorem presentation {c : ℕ → RealCode} (hc : Computable₂ c) : ∃ a, presents a c := by
  have h : Computable (fun n : ℕ => c n.unpair.1 n.unpair.2) :=
    hc.comp (Primrec.fst.comp Primrec.unpair).to_comp (Primrec.snd.comp Primrec.unpair).to_comp
  obtain ⟨a, ha⟩ := exists_code.mp (Partrec.nat_iff.mp (Computable.encode_iff.mpr h).partrec)
  exact ⟨a, fun j k => by simp [ha]⟩

def outside (a : Code) (v : Cell) : Prop :=
  ∃ j < v.length, ∃ k < v.length,
    evaln v.length a (Nat.pair j (encode ((v.getD j []).take k))) = some (encode false)

private theorem outside_prim (a : Code) : PrimrecPred (outside a) := by
  have step : PrimrecRel (fun k (p : ℕ × Cell) =>
      evaln p.2.length a (Nat.pair p.1 (encode ((p.2.getD p.1 []).take k))) =
        some (encode false)) := by
    have hv : Primrec (fun p : ℕ × ℕ × Cell => p.2.2) := Primrec.snd.comp .snd
    have hj : Primrec (fun p : ℕ × ℕ × Cell => p.2.1) := Primrec.fst.comp .snd
    have hw := Primrec.list_take.comp .fst ((Primrec.list_getD []).comp hv hj)
    exact Primrec.eq.comp (primrec_evaln.comp
      (((Primrec.list_length.comp hv).pair (.const a)).pair
        (Primrec₂.natPair.comp hj (Primrec.encode.comp hw)))) (.const (some (encode false)))
  have row : PrimrecRel (fun j (v : Cell) => ∃ k < v.length,
      evaln v.length a (Nat.pair j (encode ((v.getD j []).take k))) = some (encode false)) := by
    apply (step.exists_mem_list.comp
      (Primrec.list_range.comp (Primrec.list_length.comp .snd)) .id).primrecRel.of_eq
    simp
  apply (row.exists_mem_list.comp (Primrec.list_range.comp Primrec.list_length) .id).of_eq
  simp [outside]

def mark (a : Code) (ps : Programs) (i e : ℕ) (v : Cell) : Prop :=
  outside a v ∨ ∃ p ∈ ps, p.evalPrefix (p.snapshot v.length) (raw v) v.length e = some i

theorem mark_prim (a : Code) (ps : Programs) :
    PrimrecRel (fun v (p : ℕ × ℕ) => mark a ps p.1 p.2 v) := by
  induction ps with
  | nil =>
    apply ((outside_prim a).comp (Primrec.fst (β := ℕ × ℕ))).primrecRel.of_eq
    simp [mark]
  | cons p ps ih =>
    have step : PrimrecRel (fun v (z : ℕ × ℕ) =>
        p.evalPrefix 0 (raw v) v.length z.2 = some z.1) :=
      Primrec.eq.comp (p.evalPrefix_prim (.const 0) (raw_prim.comp .fst)
        (Primrec.list_length.comp .fst) (Primrec.snd.comp .snd))
        (Primrec.option_some.comp (Primrec.fst.comp .snd))
    apply ((step.comp .fst .snd).or (ih.comp .fst .snd)).primrecRel.of_eq
    intro v z
    simp [mark, DNCFamily.snapshot_empty, or_left_comm]

def robust (a : Code) (ps : Programs) (d e n i : ℕ) : Prop :=
  ∀ B ∈ boxes d n, ∃ v ∈ cells n, inside B v ∧ mark a ps i e v

private theorem robust_prim (a : Code) (ps : Programs) (d : ℕ) :
    PrimrecRel (fun e (z : ℕ × ℕ) => robust a ps d e z.1 z.2) := by
  have step : PrimrecRel (fun v (t : Box × ℕ × ℕ × ℕ) =>
      inside t.1 v ∧ mark a ps t.2.2.2 t.2.1 v) :=
    ((inside_prim.comp (Primrec.fst.comp .snd) .fst).and
      ((mark_prim a ps).comp .fst (((Primrec.snd.comp .snd).comp (Primrec.snd.comp .snd)).pair
        (Primrec.fst.comp (Primrec.snd.comp .snd))))).primrecRel
  have hb : PrimrecRel (fun B (p : ℕ × ℕ × ℕ) =>
      ∃ v ∈ cells p.2.1, inside B v ∧ mark a ps p.2.2 p.1 v) :=
    (step.exists_mem_list.comp
      (cells_prim.comp (Primrec.fst.comp (Primrec.snd.comp .snd))) .id).primrecRel
  exact (hb.forall_mem_list.comp ((boxes_prim d).comp (Primrec.fst.comp .snd)) .id).primrecRel

private theorem robust_of_total {d e n : ℕ} {a : Code} {ps : Programs} (hd : 2 ≤ d)
    (h : ∀ v ∈ cells n, ∃ i < d, mark a ps i e v) : ∃ i < d, robust a ps d e n i := by
  by_contra! hn
  have hb (i) : ∃ B : Box, i < d → B ∈ boxes d n ∧
      ∀ v ∈ cells n, inside B v → ¬mark a ps i e v := by
    by_cases hi : i < d
    · have hf := hn i hi
      unfold robust at hf
      push Not at hf
      obtain ⟨B, hB⟩ := hf
      exact ⟨B, fun _ => hB⟩
    · exact ⟨[], fun h' => (hi h').elim⟩
  choose B hB using hb
  obtain ⟨v, hv, hin⟩ := common_cell hd B (fun i hi => (hB i hi).1)
  obtain ⟨i, hi, hm⟩ := h v hv
  exact (hB i hi).2 v hv (hin i hi) hm

open scoped Classical in
private noncomputable def scan (a : Code) (ps : Programs) (d e z : ℕ) : Option ℕ :=
  if z.unpair.2 < d ∧ robust a ps d e z.unpair.1 z.unpair.2 then some z.unpair.2 else none

open scoped Classical in
private theorem scan_prim (a : Code) (ps : Programs) (d : ℕ) : Primrec₂ (scan a ps d) := by
  have hz : Primrec (fun p : ℕ × ℕ => p.2.unpair) := Primrec.unpair.comp .snd
  have hi := Primrec.snd.comp hz
  exact (Primrec.ite ((Primrec.nat_lt.comp hi (.const d)).and
    ((robust_prim a ps d).comp .fst hz)) (Primrec.option_some.comp hi) (.const none)).to₂

/-- The finite search uses only bounded simulations, not the measures
of subsets of the path spaces. -/
theorem diagonal_of_robust {d : ℕ} {a : Code} {ps : Programs}
    (h : ∀ e, ∃ n, ∃ i < d, robust a ps d e n i) :
    ∃ e i n, i ∈ eval (ofNat Code e) e ∧ robust a ps d e n i := by
  have hp := Partrec.nat_iff.mp (Partrec.rfindOpt (scan_prim a ps d).to_comp)
  obtain ⟨c, hc⟩ := exists_code.mp hp
  obtain ⟨n, i, hi, hr⟩ := h (encode c)
  have hd' : (Nat.rfindOpt (scan a ps d (encode c))).Dom := by
    exact Nat.rfindOpt_dom.mpr ⟨Nat.pair n i, i, by simp [scan, hi, hr]⟩
  obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp hd'
  obtain ⟨z, hz⟩ := Nat.rfindOpt_spec hb
  refine ⟨encode c, b, z.unpair.1, ?_, ?_⟩
  · rwa [ofNat_encode, hc]
  · unfold scan at hz
    split at hz
    · next hh =>
      obtain rfl := Option.some.inj hz
      exact hh.2
    · cases hz

theorem diagonal {d : ℕ} {a : Code} {ps : Programs} (hd : 2 ≤ d)
    (h : ∀ e, ∃ n, ∀ v ∈ cells n, ∃ i < d, mark a ps i e v) :
    ∃ e i n, i ∈ eval (ofNat Code e) e ∧ robust a ps d e n i := by
  apply diagonal_of_robust
  intro e
  obtain ⟨n, hn⟩ := h e
  exact ⟨n, robust_of_total hd hn⟩

end Positive_Trees.Sharp
