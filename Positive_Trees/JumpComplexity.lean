module

public import Positive_Trees.OracleJump
public import Positive_Trees.Halting
public import Positive_Trees.DegreeDefs

@[expose] public section

namespace Positive_Trees

open Denumerable Encodable Nat.Partrec Nat.Partrec.Code Jump

theorem halting_seen_iff (i : ℕ) : halting i = true ↔ ∃ t, haltSeen i t = true := by
  rw [halting_iff, Part.dom_iff_mem]
  simp only [haltSeen, decide_eq_true_eq, Option.ne_none_iff_exists', ← Option.mem_def,
    evaln_complete]
  exact exists_comm

/-- The halting set has a Π⁰₂ presentation. -/
theorem halting_pi02 : IsPi02 halting := by
  refine ⟨fun i _ t => haltSeen i t, (haltSeen_prim.comp .fst (Primrec.snd.comp .snd)).to_comp,
    fun i => ?_⟩
  simp [halting_seen_iff]

namespace Jump

private def approx (n t : ℕ) := seg (fun j => haltSeen j t) n

private theorem approx_prim : Primrec₂ approx := by
  apply (Primrec.list_map (Primrec.list_range.comp Primrec.fst)
    (haltSeen_prim.comp .snd (Primrec.snd.comp .fst)).to₂).of_eq
  intro p
  apply List.ext_getElem (by simp [approx])
  intro i hi hj
  simp [approx, seg]

private theorem stable (n : ℕ) : ∃ m, ∀ t ≥ m, approx n t = seg halting n := by
  have h (i) : ∃ s, ∀ t ≥ s, haltSeen i t = halting i := by
    by_cases hi : halting i = true
    · obtain ⟨s, hs⟩ := (halting_seen_iff i).mp hi
      refine ⟨s, fun t ht => ?_⟩
      rw [hi]
      simp only [haltSeen, decide_eq_true_eq, Option.ne_none_iff_exists'] at hs ⊢
      obtain ⟨v, hv⟩ := hs
      exact ⟨v, evaln_mono ht (x := v) hv⟩
    · refine ⟨0, fun t _ => Bool.eq_iff_iff.mpr ⟨fun ht => ?_, fun h => (hi h).elim⟩⟩
      exact (halting_seen_iff i).mpr ⟨t, ht⟩
  choose s hs using h
  refine ⟨(Finset.range n).sup s, fun t ht => seg_ext fun i hi => ?_⟩
  exact hs i t ((Finset.le_sup (f := s) (Finset.mem_range.mpr hi)).trans ht)

end Jump

/-- Nonmembership in the jump of the ordinary halting set has a computable ∀∃ test. -/
theorem jump_complement_pi02 : IsPi02 (fun i => !(oracleJump halting i)) := by
  classical
  let R (e k t : ℕ) := k.unpair.2.unpair.2 ≤ t ∧
    ¬accepts e e (encode (approx k.unpair.1 t)) k.unpair.2.unpair.1
  have hr : PrimrecPred (fun p : ℕ × ℕ × ℕ => R p.1 p.2.1 p.2.2) := by
    have u : Primrec (fun p : ℕ × ℕ × ℕ => p.2.1.unpair) :=
      Primrec.unpair.comp (Primrec.fst.comp .snd)
    have v := Primrec.unpair.comp (Primrec.snd.comp u)
    have a := approx_prim.comp (Primrec.fst.comp u) (Primrec.snd.comp .snd)
    exact (Primrec.nat_le.comp (Primrec.snd.comp v) (Primrec.snd.comp .snd)).and
      (accepts_prim.comp (Primrec.fst.pair (Primrec.fst.pair
        ((Primrec.encode.comp a).pair (Primrec.fst.comp v))))).not
  refine ⟨fun e k t => decide (R e k t), hr.decide.to_comp, fun e => ?_⟩
  simp only [Bool.not_eq_true', ← Bool.not_eq_true, oracleJump_iff, decide_eq_true_eq]
  constructor
  · intro h k
    obtain ⟨m, hm⟩ := stable k.unpair.1
    refine ⟨m + k.unpair.2.unpair.2, Nat.le_add_left _ _, fun ha => ?_⟩
    rw [hm _ (Nat.le_add_right _ _)] at ha
    exact h ⟨_, _, ha⟩
  · rintro h ⟨n, s, ha⟩
    obtain ⟨m, hm⟩ := stable n
    obtain ⟨t, ht⟩ := h (Nat.pair n (Nat.pair s m))
    simp only [R, Nat.unpair_pair] at ht
    exact ht.2 (by rwa [hm t ht.1])

end Positive_Trees
