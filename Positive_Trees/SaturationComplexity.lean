module

public import Positive_Trees.EndpointPA
public import Positive_Trees.Saturation
public import Positive_Trees.DegreeDefs

@[expose] public section

namespace Positive_Trees

open Fair Sharp Packet.Program

/-- The rows whose supported words attain the threshold at some finite level. -/
noncomputable def saturatedRows (d : ℕ) (c : ℕ → RealCode) : RealCode := by
  classical
  exact fun j => decide (saturated d (unpack (c j)))

/-- Membership in the index set is exactly finite saturation of the row. -/
theorem saturatedRows_spec (d : ℕ) (c : ℕ → RealCode) (j : ℕ) :
    saturatedRows d c j = true ↔ saturated d (unpack (c j)) := by
  simp only [saturatedRows, decide_eq_true_eq]

private noncomputable def certified (R : SupportTest) (i n t : ℕ) : List Word := by
  classical
  exact (Density.words n).filter (fun w => R i w t)

private theorem certified_prim {R : SupportTest}
    (hr : PrimrecRel (fun (p : ℕ × Word) t => R p.1 p.2 t)) :
    Primrec (fun p : ℕ × ℕ × ℕ => certified R p.1 p.2.1 p.2.2) := by
  classical
  have h : PrimrecRel (fun w (p : ℕ × ℕ × ℕ) => R p.1 w p.2.2) :=
    (hr.comp ((Primrec.fst.comp .snd).pair .fst)
      (Primrec.snd.comp (Primrec.snd.comp .snd))).primrecRel
  exact h.listFilter.comp (words_prim.comp (Primrec.fst.comp .snd)) .id

private theorem certified_iff {R : SupportTest} {d : ℕ} (hd : 2 ≤ d)
    (mono : ∀ j w {s t}, s ≤ t → R j w s → R j w t)
    {i : ℕ} {T : Tree} (hm : 1 - 1 / (d : ℝ) ≤ μ.real {x | Path T x})
    (hs : ∀ w, supported T w ↔ ∃ t, R i w t) (n : ℕ) :
    (∃ t, large d n (certified R i n t)) ↔ ¬saturatedAt d T n := by
  classical
  let A := levelWords (supported T) n
  let C (t) := levelWords (fun w => w ∈ certified R i n t) n
  have sub (t) : C t ⊆ A := by
    intro w hw
    obtain ⟨h, hl⟩ := mem_levelWords.mp hw
    exact mem_levelWords.mpr ⟨(hs w).mpr ⟨t, of_decide_eq_true (List.mem_filter.mp h).2⟩, hl⟩
  simp only [large, ← card_levelWords]
  constructor
  · rintro ⟨t, h⟩ he
    exact h.not_ge ((Nat.mul_le_mul_left d (Finset.card_le_card (sub t))).trans_eq he)
  · intro he
    have each (w : Word) : ∃ t, supported T w → R i w t := by
      by_cases hw : supported T w
      · obtain ⟨t, ht⟩ := (hs w).mp hw
        exact ⟨t, fun _ => ht⟩
      · exact ⟨0, fun h => (hw h).elim⟩
    choose time htime using each
    have back : A ⊆ C (A.sup time) := by
      intro w hw
      obtain ⟨hp, hl⟩ := mem_levelWords.mp hw
      refine mem_levelWords.mpr ⟨List.mem_filter.mpr ⟨(Density.mem_words _ _).mpr hl, ?_⟩, hl⟩
      exact decide_eq_true (mono i w (Finset.le_sup (f := time) hw) (htime w hp))
    refine ⟨A.sup time, lt_of_lt_of_le ?_ (Nat.mul_le_mul_left d (Finset.card_le_card back))⟩
    exact (support_ge hd hm n).lt_of_ne (fun h => he h.symm)

/-- Under the common lower bound, the saturated rows are the exact rows
minus a Π⁰₂ set, even without a covering list. -/
theorem saturated_rows_diff_pi02 {d : ℕ} (hd : 2 ≤ d) {c : ℕ → RealCode} (hc : Computable₂ c)
    (ht : ∀ j, Closed (unpack (c j)))
    (hm : ∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x}) :
    ∃ B : RealCode, IsPi02 B ∧ saturatedRows d c = fun i => endpointRows d c i && !(B i) := by
  classical
  obtain ⟨R, hr, mono, hs⟩ := support_test hd hc ht
  let b (i n t : ℕ) := large d n (certified R i n t)
  let B : RealCode := fun i => decide (∀ n, ∃ t, b i n t)
  refine ⟨B, ⟨fun i n t => decide (b i n t), ?_, fun i => by simp [B]⟩, ?_⟩
  · exact ((large_prim d).comp (certified_prim hr) (Primrec.fst.comp .snd)).decide.to_comp
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [saturatedRows_spec, Bool.and_eq_true, endpointRows_spec d c i, Bool.not_eq_true',
    B, decide_eq_false_iff_not]
  constructor
  · intro h
    have he := measure_of_saturated hd (hm i) h
    obtain ⟨n, hn⟩ := h
    exact ⟨he, fun hall => (certified_iff hd mono (hm i) (hs i he) n).mp (hall n) hn⟩
  · rintro ⟨he, hh⟩
    by_contra hn
    exact hh fun n => (certified_iff hd mono (hm i) (hs i he) n).mpr (fun h => hn ⟨n, h⟩)

end Positive_Trees
