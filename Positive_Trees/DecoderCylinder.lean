module

public import Positive_Trees.CodingSlots
public import Positive_Trees.DegreePadding
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.MetricSpace.PiNat

@[expose] public section

namespace Positive_Trees.BoundedUse

open Encodable Translations

abbrev Decoder := {u : ℕ → ℕ // Computable u} × {f : ℕ × Word → Part Bool // Partrec f}

theorem countable_decoders (α : Type) [Primcodable α] :
    Countable ({u : ℕ → ℕ // Computable u} × {f : ℕ × Word → Part α // Partrec f}) := by
  let code (f : {f : ℕ × Word → Part α // Partrec f}) :
      {g : ℕ →. ℕ // Partrec g} :=
    ⟨_, Partrec.nat_iff.mpr f.property⟩
  have : Function.Injective code := by
    intro f g e
    apply Subtype.ext
    funext p
    have he := congrFun (congrArg Subtype.val e) (encode p)
    change Part.bind (decode (α := ℕ × Word) (encode p)) (fun a => (f.val a).map encode) =
      Part.bind (decode (α := ℕ × Word) (encode p)) (fun a => (g.val a).map encode) at he
    simp only [encodek, Part.coe_some, Part.bind_some] at he
    apply Part.ext
    intro b
    have eq := congrArg (fun t : Part ℕ => encode b ∈ t) he
    simpa only [Part.mem_map_iff, encode_injective.eq_iff, exists_eq_right, eq_iff_iff] using eq
  have := this.countable
  infer_instance

noncomputable def output (p : Decoder) (y : RealCode) : RealCode := by
  classical
  exact fun i => decide (true ∈ p.2.val (i, seg (merge halting y) (p.1.val i)))

private def good (L N : RealCode) (d : Decoder × Decoder) : Set RealCode :=
  {y | ∀ i, output d.1 y i ∈ d.1.2.val (i, seg (merge halting y) (d.1.1.val i)) ∧
    (L i = true → output d.1 y i = true) ∧ (output d.1 y i = true → N i = true) ∧
    y i ∈ d.2.2.val (2*i+1, seg (output d.1 y) (d.2.1.val (2*i+1)))}

theorem merge_seg {u v : RealCode} {n : ℕ} (h : seg u n = seg v n) :
    seg (merge halting u) n = seg (merge halting v) n := by
  refine seg_ext fun i hi => ?_
  simp only [merge, seg_eq_iff.mp h (i / 2) (by omega)]

private theorem closed_good (L N : RealCode) (d : Decoder × Decoder) :
    IsClosed (good L N d) := by
  apply isClosed_of_closure_subset
  intro y h i
  let m := d.2.1.val (2*i+1)
  let n := i + 1 + d.1.1.val i + totalUse d.1.1.val m
  obtain ⟨z, hz, hgood⟩ := mem_closure_iff.mp h _ (Fair.cylinder_clopen (seg y n)).isOpen
    (mem_seg.mpr rfl)
  have he := seg_eq_iff.mp (mem_seg.mp hz)
  have eq (j : ℕ) (hj : d.1.1.val j ≤ n) : seg (merge halting z) (d.1.1.val j) =
      seg (merge halting y) (d.1.1.val j) :=
    merge_seg (seg_ext fun k hk => he k (hk.trans_le hj))
  have same (j : ℕ) (hj : d.1.1.val j ≤ n) : output d.1 z j = output d.1 y j := by
    unfold output
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, eq j hj]
  have hm : seg (output d.1 z) m = seg (output d.1 y) m :=
    seg_ext fun j hj => same j ((use_le _ hj).trans (Nat.le_add_left _ _))
  have r := hgood i
  rw [he i (by unfold n; omega), same i (by unfold n; omega), eq i (by unfold n; omega), hm] at r
  exact r

/-- Parameters Y for which some separator has the weak truth-table degree of K ⊕ Y. -/
def parameters (L N : RealCode) : Set RealCode :=
  {y | ∃ X : RealCode, (∀ i, L i = true → X i = true) ∧ (∀ i, X i = true → N i = true) ∧
    SameWttDegree X (merge halting y)}

/-- Nonmeagreness gives one pair of decoders working throughout a cylinder. -/
theorem cylinder_pair {L N : RealCode} (h : ¬ IsMeagre (parameters L N)) :
    ∃ (s : Word) (p q : Decoder), ∀ y : RealCode, ∀ i,
      output p (prepend s y) i ∈ p.2.val (i, seg (merge halting (prepend s y)) (p.1.val i)) ∧
      (L i = true → output p (prepend s y) i = true) ∧
      (output p (prepend s y) i = true → N i = true) ∧
      prepend s y i ∈ q.2.val (2*i+1, seg (output p (prepend s y)) (q.1.val (2*i+1))) := by
  have cover : parameters L N ⊆ ⋃ d, good L N d := by
    rintro y ⟨x, hl, hn, ⟨u, hu, f, hf, a⟩, v, hv, g, hg, b⟩
    apply Set.mem_iUnion.mpr
    let p : Decoder := (⟨u, hu⟩, ⟨f, hf⟩)
    have eq : output p y = x := by
      funext i
      have hi := a _ (Set.mem_singleton _) i
      apply Bool.eq_iff_iff.mpr
      simp only [output, decide_eq_true_eq]
      exact ⟨fun hit => Part.mem_unique hi hit, fun e => e ▸ hi⟩
    refine ⟨(p, ⟨v, hv⟩, ⟨g, hg⟩), fun i => ?_⟩
    dsimp only
    rw [eq]
    refine ⟨a _ (Set.mem_singleton _) i, hl i, hn i, ?_⟩
    simpa [merge, show (2*i+1)/2 = i by omega] using b x (Set.mem_singleton _) (2*i+1)
  have : Countable Decoder := countable_decoders Bool
  have ex : ∃ d, (interior (good L N d)).Nonempty := by
    by_contra! he
    apply h
    refine IsMeagre.mono cover ?_
    exact isMeagre_iUnion fun d =>
      ((closed_good L N d).isNowhereDense_iff.mpr (he d)).isMeagre
  obtain ⟨⟨p,q⟩, y, hy⟩ := ex
  obtain ⟨_, ⟨x,n,rfl⟩, _, hs⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open
      hy isOpen_interior
  refine ⟨seg x n, p, q, fun z => interior_subset (hs (PiNat.mem_cylinder_iff.mpr ?_))⟩
  intro i hi
  simp [prepend, hi, seg_get]

end Positive_Trees.BoundedUse
