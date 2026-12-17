module

public import Positive_Trees.ProperMachine

@[expose] public section

namespace Positive_Trees.Deficiency

open Encodable Denumerable Nat.Partrec.Code
open Nat.Partrec (Code)

private abbrev Entry := Option (Word × Word)

/-- Dovetail the candidate enumerators. Nonterminating computations and
invalid outputs cannot create entries. -/
private def raw (e : ℕ) : Machine := fun n =>
  (evaln n.unpair.2 (ofNat Code e) n.unpair.1).bind fun k =>
    (Encodable.decode (α := Entry) k).getD none

private theorem raw_prim : Primrec₂ raw := by
  have idx := Primrec.unpair.comp (Primrec.snd (α := ℕ) (β := ℕ))
  have h := primrec_evaln.comp (((Primrec.snd.comp idx).pair
    ((Primrec.ofNat Code).comp .fst)).pair (Primrec.fst.comp idx))
  exact (Primrec.option_bind₁
    (Primrec.option_getD.comp Primrec.decode (.const none))).comp h

private theorem raw_complete {N : Machine} (hn : Computable N) :
    ∃ e, ∀ p v, Describes (raw e) p v ↔ Describes N p v := by
  have hp : Nat.Partrec (fun n => Part.some (encode (N n))) :=
    Partrec.nat_iff.mp (Computable.encode_iff.mpr hn).partrec
  obtain ⟨c, hc⟩ := exists_code.mp hp
  refine ⟨encode c, fun p v => ?_⟩
  constructor
  · rintro ⟨j, hj⟩
    unfold raw at hj
    rw [ofNat_encode] at hj
    cases he : evaln j.unpair.2 c j.unpair.1 with
    | none => simp [he] at hj
    | some k =>
      have hk : k ∈ eval c j.unpair.1 := evaln_complete.mpr ⟨_, he⟩
      simp [hc] at hk
      exact ⟨j.unpair.1, by simpa only [he, hk, Option.bind_some, encodek, Option.getD_some] using hj⟩
  · rintro ⟨j, hj⟩
    have hk : encode (N j) ∈ eval c j := by simp [hc]
    obtain ⟨m, hm⟩ := evaln_complete.mp hk
    change evaln m c j = some (encode (N j)) at hm
    exact ⟨Nat.pair j m, by simp [raw, ofNat_encode, hm, encodek, hj]⟩

private def input (u : Entry) : Word := (u.getD ([], [])).1

private def compatible (a b : Entry) : Prop :=
  a = none ∨ a = b ∨ ¬(input a <+: input b ∨ input b <+: input a)

private instance (a b : Entry) : Decidable (compatible a b) := by
  unfold compatible
  infer_instance

private theorem compat_prim : PrimrecRel compatible := by
  have hu : Primrec input :=
    Primrec.fst.comp (Primrec.option_getD.comp .id (.const ([], [])))
  have hp : PrimrecRel (fun u v : Word => u <+: v) := by
    refine (Primrec.eq.comp .fst
      (Primrec.list_take.comp (Primrec.list_length.comp .fst) .snd)).primrecRel.of_eq ?_
    exact fun _ _ => List.prefix_iff_eq_take.symm
  exact (Primrec.eq.comp .fst (.const none)).or
    ((Primrec.eq.comp .fst .snd).or (((hp.comp (hu.comp .fst) (hu.comp .snd)).or
      (hp.comp (hu.comp .snd) (hu.comp .fst))).not))

/-- Test compatibility with every previous raw observation. This stronger
filter avoids recursion and leaves every genuine prefix-free graph intact. -/
private def good (z : ℕ × ℕ) : Prop :=
  ∀ j < z.2, compatible (raw z.1 j) (raw z.1 z.2)

private instance (z : ℕ × ℕ) : Decidable (good z) := by unfold good; infer_instance

private theorem good_prim : PrimrecPred good := by
  have rel : PrimrecRel (fun (j : ℕ) (z : ℕ × ℕ) =>
      compatible (raw z.1 j) (raw z.1 z.2)) :=
    compat_prim.comp (raw_prim.comp (Primrec.fst.comp .snd) .fst)
      (raw_prim.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd))
  exact (rel.forall_mem_list.comp (Primrec.list_range.comp .snd) .id).of_eq (by simp [good])

private def universal : Machine := fun n =>
  if good n.unpair then
    (raw n.unpair.1 n.unpair.2).map fun a => (tag n.unpair.1 a.1, a.2)
  else none

private theorem universal_prim : Primrec universal := by
  have e := Primrec.fst.comp Primrec.unpair
  exact Primrec.ite (good_prim.comp .unpair)
    (Primrec.option_map (raw_prim.comp e (Primrec.snd.comp .unpair))
      ((tag_prim.comp (e.comp .fst) (Primrec.fst.comp .snd)).pair (Primrec.snd.comp .snd)).to₂)
    (.const none)

private theorem universal_spec {q v : Word} :
    Describes universal q v ↔
      ∃ e n p, q = tag e p ∧ raw e n = some (p, v) ∧ good (e, n) := by
  constructor
  · rintro ⟨k, hk⟩
    unfold universal at hk
    split at hk
    · obtain ⟨⟨p, w⟩, hm, he⟩ := Option.map_eq_some_iff.mp hk
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨_, _, _, rfl, hm, by assumption⟩
    · contradiction
  · rintro ⟨e, n, p, rfl, hm, hg⟩
    exact ⟨Nat.pair e n, by simp [universal, hm, hg]⟩

private theorem universal_free : Free universal := by
  intro p v q w hp hq h
  obtain ⟨e, n, a, rfl, hna, hn⟩ := universal_spec.mp hp
  obtain ⟨f, m, b, rfl, hmb, hm⟩ := universal_spec.mp hq
  obtain ⟨rfl, le⟩ := tag_prefix.mp h
  have he : (a, v) = (b, w) := by
    rcases lt_trichotomy n m with hlt | rfl | hgt
    · have hc : compatible (raw e n) (raw e m) := hm n hlt
      simpa [compatible, hna, hmb, input, le] using hc
    · exact Option.some.inj (hna.symm.trans hmb)
    · have hc : compatible (raw e m) (raw e n) := hn m hgt
      symm
      simpa [compatible, hna, hmb, input, le] using hc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  rfl

/-- There is a single computable prefix-free graph that realizes all others
with only an additive constant in the length of a description. -/
theorem exists_optimal : ∃ M, Optimal M := by
  refine ⟨universal, universal_prim.to_comp, universal_free, ?_⟩
  intro N hc hf
  obtain ⟨e, he⟩ := raw_complete hc
  refine ⟨e+1, fun p v hp => ?_⟩
  obtain ⟨n, hn⟩ := (he p v).mpr hp
  refine ⟨tag e p, universal_spec.mpr ⟨e, n, p, rfl, hn, ?_⟩, by rw [tag_length]; omega⟩
  intro j _
  change compatible (raw e j) (raw e n)
  rw [hn]
  cases hj : raw e j with
  | none => exact Or.inl rfl
  | some a =>
    have ha := (he a.1 a.2).mp ⟨j, hj⟩
    right
    by_cases h : a.1 <+: p ∨ p <+: a.1
    · left
      apply congrArg some
      rcases h with h | h
      · exact hf ha hp h
      · exact (hf hp ha h).symm
    · exact Or.inr h

end Positive_Trees.Deficiency
