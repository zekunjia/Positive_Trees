module

public import Positive_Trees.DNCPrograms
public import Positive_Trees.SupportTest

@[expose] public section

namespace Positive_Trees

open Fair Nat.Partrec Nat.Partrec.Code

namespace Sharp

/-- Bounded simulations enumerate the same lower cut, using zero for pending results. -/
private theorem primitive_bounds {b : ℕ → ℕ → ℕ × ℕ} (hb : Computable₂ b) :
    ∃ r : ℕ → ℕ → ℕ × ℕ, Primrec₂ r ∧ ∀ j (q : ℝ),
      (∃ k, q < ((b j k).1 : ℝ) / ((b j k).2 + 1)) ↔
      (∃ k, q < ((r j k).1 : ℝ) / ((r j k).2 + 1)) := by
  have h : Computable (fun n : ℕ => b n.unpair.1 n.unpair.2) :=
    hb.comp (Primrec.fst.comp Primrec.unpair).to_comp (Primrec.snd.comp Primrec.unpair).to_comp
  let pack (p : ℕ × ℕ) := Nat.pair p.1 p.2
  have hpack : Primrec pack := Primrec₂.natPair.comp .fst .snd
  obtain ⟨a, ha⟩ := exists_code.mp (Partrec.nat_iff.mp (hpack.to_comp.comp h).partrec)
  let r (j z : ℕ) :=
    ((evaln z.unpair.2 a (Nat.pair j z.unpair.1)).getD 0).unpair
  have hr : Primrec₂ r := by
    have hz := Primrec.unpair.comp (Primrec.snd (α := ℕ))
    exact (Primrec.unpair.comp (Primrec.option_getD.comp (primrec_evaln.comp
      (((Primrec.snd.comp hz).pair (.const a)).pair
        (Primrec₂.natPair.comp .fst (Primrec.fst.comp hz)))) (.const 0))).to₂
  refine ⟨r, hr, fun j q => ?_⟩
  constructor
  · rintro ⟨k, hk⟩
    have he : pack (b j k) ∈ eval a (Nat.pair j k) := by simp [ha]
    obtain ⟨t, ht⟩ := evaln_complete.mp he
    refine ⟨Nat.pair k t, ?_⟩
    have heq : r j (Nat.pair k t) = b j k := by
      unfold r
      rw [Nat.unpair_pair, ht, Option.getD_some]
      simp [pack]
    rwa [heq]
  · rintro ⟨z, hz⟩
    refine ⟨z.unpair.1, ?_⟩
    cases he : evaln z.unpair.2 a (Nat.pair j z.unpair.1) with
    | none =>
      have hq : q < 0 := by simpa [r, he] using hz
      exact hq.trans_le (by positivity)
    | some v =>
      have hv : v = pack (b j z.unpair.1) := by simpa [ha] using evaln_sound he
      simpa [r, he, hv, pack] using hz

/-- Searching both children in parallel is total on the supported prefixes. -/
private theorem child_search {T : ℕ → Tree} {R : ℕ → Word → ℕ → Prop}
    (hr : PrimrecRel (fun (p : ℕ × Word) t => R p.1 p.2 t))
    (hs : ∀ j w, supported (T j) w ↔ ∃ t, R j w t) :
    ∃ F : ℕ × Word → Part Word, Partrec F ∧ ∀ j w, supported (T j) w →
      ∃ b : Bool, w ++ [b] ∈ F (j, w) ∧ supported (T j) (w ++ [b]) := by
  classical
  let child (w : Word) (z : ℕ) := w ++ [decide (z.unpair.2 = 0)]
  let check (p : ℕ × Word) (z : ℕ) :=
    if R p.1 (child p.2 z) z.unpair.1 then some (child p.2 z) else none
  have hc : Primrec₂ check := by
    have hz := Primrec.unpair.comp (Primrec.snd (α := ℕ × Word))
    have hw : Primrec (fun p : (ℕ × Word) × ℕ => child p.1.2 p.2) :=
      Primrec.list_concat.comp (Primrec.snd.comp .fst)
        (Primrec.eq.comp (Primrec.snd.comp hz) (.const 0)).decide
    exact (Primrec.ite (hr.comp ((Primrec.fst.comp .fst).pair hw) (Primrec.fst.comp hz))
      (Primrec.option_some.comp hw) (.const none)).to₂
  refine ⟨fun p => Nat.rfindOpt (check p), Partrec.rfindOpt hc.to_comp, ?_⟩
  intro j w hw
  obtain ⟨b, hb⟩ := supported_child hw
  obtain ⟨t, ht⟩ := (hs j _).mp hb
  have hdom : (Nat.rfindOpt (check (j, w))).Dom := by
    refine Nat.rfindOpt_dom.mpr ⟨Nat.pair t (!b).toNat, w ++ [b], ?_⟩
    cases b <;> simp [check, child, ht]
  obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hdom
  obtain ⟨z, hz⟩ := Nat.rfindOpt_spec hv
  unfold check at hz
  split at hz
  · next h =>
    have he : child w z = v := Option.mem_some_iff.mp hz
    subst v
    exact ⟨_, hv, (hs j _).mpr ⟨z.unpair.1, h⟩⟩
  · cases hz

private theorem table_of_support {T : ℕ → Tree} (hp : ∀ j, 0 < μ.real {x | Path (T j) x})
    {R : ℕ → Word → ℕ → Prop} (hr : PrimrecRel (fun (p : ℕ × Word) t => R p.1 p.2 t))
    (hs : ∀ j w, supported (T j) w ↔ ∃ t, R j w t) :
    ∃ y : RealCode, Computable y ∧ ∀ j, Path (T j) (row y j) := by
  obtain ⟨F, hf, next⟩ := child_search hr hs
  choose! b hb using next
  let step (j : ℕ) (w : Word) := w ++ [b j w]
  let u (j : ℕ) := chain (step j) []
  have root (j : ℕ) : supported (T j) [] := by
    simpa [supported, cylinder, seg] using hp j
  have live (j n : ℕ) : supported (T j) (u j n) := by
    induction n with
    | zero => exact root j
    | succ n ih => exact (hb j _ ih).2
  have hu : Computable₂ u := by
    have hstep : Partrec₂ (fun (p : ℕ × ℕ) (v : ℕ × Word) => F (p.1, v.2)) :=
      (hf.comp ((Computable.fst.comp .fst).pair (Computable.snd.comp .snd))).to₂
    have hrec := Partrec.nat_rec Computable.snd (Partrec.const' (Part.some ([] : Word))) hstep
    apply hrec.of_eq_tot
    rintro ⟨j, n⟩
    induction n with
    | zero => exact Part.mem_some _
    | succ n ih => exact Part.mem_bind ih (hb j _ (live j n)).1
  let y : RealCode := fun z => limitBits (u z.unpair.1) z.unpair.2
  refine ⟨y, ?_, ?_⟩
  · have l := (Primrec.fst.comp Primrec.unpair).to_comp
    have r := (Primrec.snd.comp Primrec.unpair).to_comp
    exact (Primrec.list_getD false).to_comp.comp (hu.comp l (Computable.succ.comp r)) r
  intro j
  have eq : row y j = limitBits (u j) := by funext i; simp [row, y]
  rw [eq]
  have hc : Closed (supported (T j)) := by
    intro s t hp ht
    exact lt_of_lt_of_le ht
      (MeasureTheory.measureReal_mono (Set.inter_subset_inter_right _ (cyl_anti hp)))
  have path : Path (supported (T j)) (limitBits (u j)) :=
    (chain_limit (f := step j) hc (root j)
      (fun w hw => ⟨(hb j _ hw).2, List.prefix_append _ _, by simp [step]⟩)).1
  exact fun n => mem_of_supported (path n)

end Sharp

/-- A uniformly computable family of positive trees admits a computable path table
when the row measures have uniform computable rational approximations from below. -/
theorem computable_table_of_lower_mass {c : ℕ → RealCode} (hc : Computable₂ c)
    (ht : ∀ j, Closed (unpack (c j))) (hp : ∀ j, 0 < μ.real {x | Path (unpack (c j)) x})
    {b : ℕ → ℕ → ℕ × ℕ} (hb : Computable₂ b)
    (hm : ∀ j (q : ℝ), q < μ.real {x | Path (unpack (c j)) x} ↔
      ∃ k, q < ((b j k).1 : ℝ) / ((b j k).2 + 1)) :
    ∃ y : RealCode, Computable y ∧ ∀ j, Path (unpack (c j)) (row y j) := by
  obtain ⟨r, hr, cuts⟩ := Sharp.primitive_bounds hb
  obtain ⟨R, hR, _, hs⟩ := Sharp.support_test_lower hc ht hr
  exact Sharp.table_of_support hp hR fun j => hs j (fun q => (hm j q).trans (cuts j q))

open Encodable in
theorem no_dnc_of_computable_table {y : RealCode} (hy : Computable y)
    (d : ℕ) (p : Packet.Program ∅) : ¬ComputesDNC d y p := by
  rintro ⟨f, hf, he⟩
  have ht : Nat.Partrec (tape y) :=
    Partrec.nat_iff.mp ((Primrec.dom_bool Bool.toNat).to_comp.comp hy).partrec
  have hp := Nat.RecursiveIn.partrec_of_oracle (O := insert (tape y) ∅)
    (fun g hg => ((Set.mem_insert_iff.mp hg).resolve_right (Set.notMem_empty g)).symm ▸ ht)
    (Packet.Program.sound y p)
  obtain ⟨c, hc⟩ := exists_code.mp hp
  apply hf.2 (encode c)
  rw [Denumerable.ofNat_encode, hc]
  exact he _

end Positive_Trees
