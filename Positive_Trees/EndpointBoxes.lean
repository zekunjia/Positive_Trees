module

public import Positive_Trees.EndpointSearch
public import Positive_Trees.SharpRestriction
public import Positive_Trees.SupportTest

@[expose] public section

namespace Positive_Trees.Sharp

open Fair Packet.Program Translations Nat.Partrec Nat.Partrec.Code

/-- A finite product has one certified word in each prescribed row,
and the usual large set of choices in every other row. -/
private theorem common_allowed {d n t : ℕ} {R : SupportTest} {w : Word} {z : Cell}
    (hd : 2 ≤ d) (hz : z ∈ cells n)
    (hr : ∀ j < n, w.getD j false = true → R j (z.getD j []) t)
    (B : ℕ → Box) (hb : ∀ i < d, B i ∈ boxes d n) :
    ∃ v ∈ cells n, ∀ i < d, allowed R w t (B i) v := by
  obtain ⟨u, hu, hi⟩ := common_cell hd B hb
  let g j := if w.getD j false then z.getD j [] else u.getD j []
  refine ⟨blockList g n, mem_cells.mpr ⟨by simp, ?_⟩, ?_⟩
  · intro j hj
    rw [blockList_get g [] hj]
    unfold g
    split
    · exact (mem_cells.mp hz).2 _ hj
    · exact (mem_cells.mp hu).2 _ hj
  · intro i hi' j hj
    rw [blockList_length] at hj
    rw [blockList_get g [] hj]
    split
    · next h => simpa only [g, h, ↓reduceIte] using hr j hj h
    · next h =>
      have hh := hi i hi' j (hj.trans_le (mem_cells.mp hu).1.ge)
      unfold g
      rw [ite_eq_right h]
      exact hh

private theorem certificate_of_total {d e n t : ℕ} {a : Code} {ps : Programs}
    {R : SupportTest} {w : Word} {z : Cell} (hd : 2 ≤ d) (hz : z ∈ cells n)
    (hr : ∀ j < n, w.getD j false = true → R j (z.getD j []) t)
    (h : ∀ v ∈ cells n, ∃ i < d, mark a ps i e v) :
    ∃ i, certificate a ps d R w e n i t := by
  by_contra! hn
  have hb (i) : ∃ B : Box, i < d → B ∈ boxes d n ∧
      ∀ v ∈ cells n, allowed R w t B v → ¬mark a ps i e v := by
    by_cases hi : i < d
    · have hf := hn i
      rw [certificate] at hf
      push Not at hf
      obtain ⟨B, hB⟩ := hf hi
      exact ⟨B, fun _ => hB⟩
    · exact ⟨[], fun h' => (hi h').elim⟩
  choose B hB using hb
  obtain ⟨v, hv, hin⟩ := common_allowed hd hz hr B (fun i hi => (hB i hi).1)
  obtain ⟨i, hi, hm⟩ := h v hv
  exact (hB i hi).2 v hv (hin i hi) hm

def exactRows (d : ℕ) (c : ℕ → RealCode) (E : RealCode) : Prop :=
  ∀ j, E j = true ↔ μ.real {x | Path (unpack (c j)) x} = 1 - 1 / (d : ℝ)

private theorem seg_bit (E : RealCode) {j n : ℕ} (hj : j < n) :
    (seg E n).getD j false = E j := by simp [seg, List.getD_eq_getElem?_getD, hj]

private theorem has_certificate {d : ℕ} {c : ℕ → RealCode} {E : RealCode}
    {ps : Programs} {a : Code} {R : SupportTest} (hd : 2 ≤ d)
    (ha : presents a c) (hm : ∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x})
    (he : exactRows d c E) (h : covers d c ps)
    (mono : ∀ j w {s t}, s ≤ t → R j w s → R j w t)
    (hs : ∀ j, μ.real {x | Path (unpack (c j)) x} = 1 - 1 / (d : ℝ) →
      ∀ w, supported (unpack (c j)) w ↔ ∃ t, R j w t)
    (e : ℕ) : ∃ n i t, certificate a ps d R (seg E n) e n i t := by
  obtain ⟨n, hn⟩ := cover_stage hd ha h e
  have hp : 0 < 1 - 1 / (d : ℝ) := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
      (by exact_mod_cast hd : (2 : ℝ) ≤ d)
    linarith
  choose z hz hz' using fun j => supported_at (hp.trans_le (hm j)) n
  have htime (j) : ∃ t, E j = true → R j (z j) t := by
    by_cases hj : E j = true
    · obtain ⟨t, ht⟩ := (hs j ((he j).mp hj) _).mp (hz' j)
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h' => (hj h').elim⟩
  choose time htime' using htime
  let t := (Finset.range n).sup time
  have hv : blockList z n ∈ cells n := by
    refine mem_cells.mpr ⟨by simp, fun j hj => ?_⟩
    rw [blockList_get z [] hj, hz]
  have hr : ∀ j < n, (seg E n).getD j false = true → R j ((blockList z n).getD j []) t := by
    intro j hj
    rw [seg_bit E hj, blockList_get z [] hj]
    exact fun h' => mono _ _ (Finset.le_sup (f := time) (Finset.mem_range.mpr hj)) (htime' j h')
  obtain ⟨i, hi⟩ := certificate_of_total hd hv hr hn
  exact ⟨n, i, t, hi⟩

theorem bad_cell {d : ℕ} {c : ℕ → RealCode} {E : RealCode} {O : Tapes}
    {ps : Programs} (hd : 2 ≤ d) (hc : Computable₂ c) (ht : ∀ j, Closed (unpack (c j)))
    (hm : ∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x})
    (he : exactRows d c E) (hn : ¬PADegree O) (ho : computes O E) (h : covers d c ps) :
    ∃ n, ∃ v ∈ cells n, (∀ j < v.length, supported (unpack (c j)) (v.getD j [])) ∧
      ∃ p ∈ ps, ∀ y, seg y v.length = raw v → ¬ComputesDNC d y p := by
  obtain ⟨a, ha⟩ := presentation hc
  obtain ⟨R, hr, mono, hs⟩ := support_test hd hc ht
  obtain ⟨e, n, i, t, hi, hcert⟩ :=
    endpoint_diagonal hd hn ho hr (has_certificate hd ha hm he h mono hs)
  let b : ℕ → RealCode := fun j => if E j then fun _ => true else c j
  have had (j) : admissible d (unpack (b j)) := by
    left
    by_cases hj : E j = true
    · have hu : {x | Path (unpack (b j)) x} = Set.univ := by
        ext x
        simp [b, hj, Path, unpack]
      rw [hu, MeasureTheory.probReal_univ]
      have : 0 < d := by omega
      exact sub_lt_self _ (by positivity)
    · rw [show b j = c j from ite_eq_right hj]
      exact lt_of_le_of_ne (hm j) (Ne.symm (mt (he j).mpr hj))
  obtain ⟨B, hB, hmasks⟩ := support_masks hd had n
  obtain ⟨v, hv, hin, hmark⟩ := hcert.2 B hB
  have supp (j) (hj : j < v.length) : supported (unpack (c j)) (v.getD j []) := by
    have hj' := hj.trans_le (mem_cells.mp hv).1.le
    have h' := hin j hj
    rw [seg_bit E hj'] at h'
    split at h'
    · next hE => exact (hs j ((he j).mp hE) _).mpr ⟨t, h'⟩
    · next hE =>
      have hb := hmasks j hj' _ h'
      rw [show b j = c j from ite_eq_right hE] at hb
      exact hb
  have good := valid_not_outside ha ht (v := v) (fun j hj => mem_of_supported (supp j hj))
  obtain ⟨p, hp, wrong⟩ := mark_sound hmark good
  refine ⟨n, v, hv, supp, p, hp, ?_⟩
  rintro y hy ⟨f, hf, hrun⟩
  exact hf.2 e (Part.mem_unique (wrong _ hy) (hrun e) ▸ hi)

end Positive_Trees.Sharp
