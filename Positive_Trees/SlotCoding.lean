module

public import Positive_Trees.CodingSlots

public section

namespace Positive_Trees.BoundedUse

open Packet.Program

private theorem combine {A B X Y : RealCode} (ha : wtt A X) (hb : wtt B X)
    {n : ℕ → ℕ} (hn : Computable n) {f : ℕ × Word × Word → Bool} (hf : Primrec f)
    (h : ∀ i, Y i = f (i, seg A (n i), seg B (n i))) : wtt Y X := by
  obtain ⟨u, hu, a, hpa, hsa⟩ := prefix_decoder ha
  obtain ⟨v, hv, b, hpb, hsb⟩ := prefix_decoder hb
  let m i := u (n i) + v (n i)
  have hm : Computable m := Primrec.nat_add.to_comp.comp (hu.comp hn) (hv.comp hn)
  let query (w : ℕ → ℕ) (p : ℕ × Word) := (n p.1, p.2.take (w (n p.1)))
  have hq {w} (hw : Computable w) : Computable (query w) :=
    (hn.comp .fst).pair (Primrec.list_take.to_comp.comp (hw.comp (hn.comp .fst)) .snd)
  have step : Computable₂ (fun p : (ℕ × Word) × Word => fun z => f (p.1.1, p.2, z)) :=
    (hf.to_comp.comp (((Computable.fst.comp .fst).comp .fst).pair
      ((Computable.snd.comp .fst).pair .snd))).to₂
  refine ⟨m, hm, _, (hpa.comp (hq hu)).bind
    (((hpb.comp ((hq hv).comp .fst)).map step).to₂), ?_⟩
  intro Z hz i
  obtain rfl := (Set.mem_singleton_iff.mp hz).symm
  have ea : query u (i, seg X (m i)) = (n i, seg X (u (n i))) := by
    simp [query, seg_take X (show u (n i) ≤ m i from Nat.le_add_right _ _)]
  have eb : query v (i, seg X (m i)) = (n i, seg X (v (n i))) := by
    simp [query, seg_take X (show v (n i) ≤ m i from Nat.le_add_left _ _)]
  simp only [ea, eb, h]
  exact Part.mem_bind (hsa _) (Part.mem_map _ (hsb _))

private theorem ones : Primrec (fun w : Word => (w.filter id).length) := by
  have hp : PrimrecPred (fun b : Bool => b = true) := Primrec.eq.comp .id (.const true)
  apply (Primrec.list_length.comp (Primrec.listFilter hp)).of_eq
  intro w
  simp
  rfl

private theorem seg_bit (X : RealCode) {i n : ℕ} (h : i < n) :
    (seg X n).getD i false = X i := by
  simp [seg, List.getD_eq_getElem?_getD, h]

private theorem write_bits {A N W : RealCode} (hw : wtt W A) (hn : wtt N A) :
    wtt (fun i => N i && (!(W i) || A ((seg W i).filter id).length)) A := by
  let mask (i : ℕ) := !(W i) || A ((seg W i).filter id).length
  have hm : wtt mask A := by
    have hp : Primrec (fun p : ℕ × Word × Word =>
        !(p.2.1.getD p.1 false) || p.2.2.getD (((p.2.1.take p.1).filter id).length) false) := by
      have w := Primrec.fst.comp (Primrec.snd (α := ℕ) (β := Word × Word))
      exact Primrec.or.comp
        (Primrec.not.comp ((Primrec.list_getD false).comp w .fst))
        ((Primrec.list_getD false).comp (Primrec.snd.comp .snd)
          (ones.comp (Primrec.list_take.comp .fst w)))
    apply combine hw (wtt.refl A) Computable.succ hp
    intro i
    have hlt : ((seg W i).filter id).length < i+1 :=
      Nat.lt_succ_of_le ((List.length_filter_le _ _).trans_eq (seg_length W i))
    simp only [mask, seg_take W (Nat.le_succ i), seg_bit W (Nat.lt_succ_self i),
      seg_bit A hlt]
  have hp : Primrec (fun p : ℕ × Word × Word =>
      p.2.1.getD p.1 false && p.2.2.getD p.1 false) :=
    Primrec.and.comp ((Primrec.list_getD false).comp (Primrec.fst.comp .snd) .fst)
      ((Primrec.list_getD false).comp (Primrec.snd.comp .snd) .fst)
  apply combine hn hm Computable.succ hp
  intro i
  simp only [seg_bit N (Nat.lt_succ_self i), seg_bit mask (Nat.lt_succ_self i)]
  rfl

private theorem read_bits {A X W : RealCode} (hw : wtt W X)
    {b : ℕ → ℕ} (hb : Computable b)
    (h : ∀ n, ∃ i < b n, W i = true ∧ ((seg W i).filter id).length = n)
    (he : ∀ i, W i = true → X i = A ((seg W i).filter id).length) : wtt A X := by
  classical
  let test (i : ℕ) (p : ℕ × Word × Word) := p.2.1.getD i false = true ∧
    ((p.2.1.take i).filter id).length = p.1 ∧ p.2.2.getD i false = true
  have hp : PrimrecRel test := by
    have w := Primrec.fst.comp (Primrec.snd.comp
      (Primrec.snd (α := ℕ) (β := ℕ × Word × Word)))
    have x := Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd (α := ℕ) (β := ℕ × Word × Word)))
    exact (Primrec.eq.comp ((Primrec.list_getD false).comp w .fst) (.const true)).and
      ((Primrec.eq.comp (ones.comp (Primrec.list_take.comp .fst w)) (Primrec.fst.comp .snd)).and
        (Primrec.eq.comp ((Primrec.list_getD false).comp x .fst) (.const true)))
  have hq : PrimrecPred (fun p : ℕ × Word × Word => ∃ i < p.2.1.length, test i p) :=
    (hp.exists_mem_list.comp (Primrec.list_range.comp
      (Primrec.list_length.comp (Primrec.fst.comp .snd))) .id).of_eq fun _ => by simp
  apply combine hw (wtt.refl X) hb hq.decide
  intro n
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, seg_length]
  constructor
  · intro hn
    obtain ⟨i, hi, hwi, hk⟩ := h n
    exact ⟨i, hi, by simp only [test, seg_bit W hi, seg_bit X hi, seg_take W hi.le, hwi,
      he i hwi, hk, hn, and_self]⟩
  · rintro ⟨i, hi, hit⟩
    simp only [test, seg_bit W hi, seg_bit X hi, seg_take W hi.le] at hit
    rw [← hit.2.1, ← he i hit.1]
    exact hit.2.2

/-- A subset of the free positions weak truth-table reducible to K with computably
bounded increasing enumeration suffices to code every weak truth-table degree above K. -/
theorem Slots.fullCone {L N : RealCode} (hs : Slots L N)
    (hl : ∀ i, L i = true → N i = true) (hn : wtt N halting)
    (hk : ∀ X : RealCode, (∀ i, L i = true → X i = true) →
      (∀ i, X i = true → N i = true) → wtt halting X) : FullCone L N := by
  obtain ⟨W, hsub, hw, b, hb, h⟩ := hs
  intro A ha
  let X : RealCode := fun i => N i && (!(W i) || A ((seg W i).filter id).length)
  have lower (i) (hi : L i = true) : X i = true := by
    have he : W i ≠ true := fun e => (hsub i e).2 hi
    simp [X, hl i hi, he]
  have upper (i) (hi : X i = true) : N i = true := (Bool.and_eq_true_iff.mp hi).1
  refine ⟨X, lower, upper, write_bits (hw.trans ha) (hn.trans ha),
    read_bits (hw.trans (hk X lower upper)) hb h ?_⟩
  intro i hi
  simp [X, (hsub i hi).1, hi]

end Positive_Trees.BoundedUse
