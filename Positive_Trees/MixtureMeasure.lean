module

public import Positive_Trees.Mixture
public import Positive_Trees.CommonSection
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Metrizable.CompletelyMetrizable

@[expose] public section

open MeasureTheory Filter Topology Set

namespace Positive_Trees.Mixture

open CommonSection

variable {B : Type} [Fintype B]

private def gated (K : B → Set RealCode) (A : Class) (i : B) : Set RealCode :=
  {x | K i ∈ A ∧ x ∈ K i}

omit [Fintype B] in
private theorem gated_measurable (K : B → Set RealCode) (hc : ∀ i, IsCompact (K i))
    (A : Class) (i : B) : MeasurableSet (gated K A i) := by
  by_cases h : K i ∈ A
  · simpa [gated, h] using (hc i).isClosed.measurableSet
  · simp [gated, h]

private theorem gated_count (K : B → Set RealCode) (A : Class) (x : RealCode) :
    count {Y | Y ∈ A ∧ x ∈ Y} K = (pattern (gated K A) x).card := by
  classical
  unfold count pattern
  congr 1

private theorem many_node_set (f : ℕ → Mixture) (A : Class) (q : ℕ) (D : Set RealCode) :
    D ∩ {x | many {K | K ∈ A ∧ x ∈ K} q (node f)} =
      ⋂ j, ⋃ n ≥ j, D ∩ {x | many {K | K ∈ A ∧ x ∈ K} q (f n)} := by
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, many, mem_iInter, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hx, h⟩ j
    obtain ⟨n, hn, ht⟩ := h j
    exact ⟨n, hn, hx, ht⟩
  · intro h
    obtain ⟨_, _, hx, _⟩ := h 0
    refine ⟨hx, fun j => ?_⟩
    obtain ⟨n, hn, _, ht⟩ := h j
    exact ⟨n, hn, ht⟩

/-- For fixed multiplicity, the points belonging to many chosen sets are Borel. -/
theorem measurable_many (M : Mixture) (hc : All {K | IsCompact K} M) (A : Class) (q : ℕ) :
    MeasurableSet {x | many {K | K ∈ A ∧ x ∈ K} q M} := by
  classical
  induction M with
  | @leaf B _ _ K =>
    let E := {I : Finset B | Fintype.card B ≤ q * I.card}
    have he : {x | many {S | S ∈ A ∧ x ∈ S} q (leaf K)} =
        ⋃ I : E, pattern (gated K A) ⁻¹' {I.val} := by
      ext x
      simp only [mem_ofPred_eq, many, gated_count, mem_iUnion, mem_preimage, mem_singleton_iff]
      exact ⟨fun hx => ⟨⟨_, hx⟩, rfl⟩, fun ⟨I, hi⟩ => hi.symm ▸ I.property⟩
    rw [he]
    exact MeasurableSet.iUnion fun I => measurable_pattern _ (gated_measurable K hc A) I.val
  | node f ih =>
    rw [← univ_inter {x | many {K | K ∈ A ∧ x ∈ K} q (node f)}, many_node_set]
    rw [All] at hc
    exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun n =>
      MeasurableSet.iUnion fun _ => MeasurableSet.univ.inter (ih n (hc n))

variable (μ : Measure RealCode) [IsProbabilityMeasure μ]

private theorem leaf_lower [Nonempty B] (K : B → Set RealCode) (hc : ∀ i, IsCompact (K i))
    (A : Class) (D : Set RealCode) {a : ℝ} {r q : ℕ} (hq : (r : ℝ) < q * (a / 2))
    (h : many {S | S ∈ A ∧ a ≤ μ.real (S ∩ D)} r (leaf K)) :
    a / 2 ≤ μ.real (D ∩ {x | many {S | S ∈ A ∧ x ∈ S} q (leaf K)}) := by
  classical
  let G := D ∩ {x | many {S | S ∈ A ∧ x ∈ S} q (leaf K)}
  let Y := D \ G
  let F := Finset.univ.filter fun i => K i ∈ A ∧ a ≤ μ.real (K i ∩ D)
  have hn : Fintype.card B ≤ r * F.card := by
    rw [many, count] at h
    simpa [F] using h
  have hf : (0 : ℝ) < F.card := Nat.cast_pos.mpr
    (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hn))
  by_contra! hsmall
  have hsum : (F.card : ℝ) * (a / 2) ≤ ∑ i, μ.real (Y ∩ gated K A i) := by
    calc
      _ = ∑ _i ∈ F, a / 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ F, μ.real (Y ∩ gated K A i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        obtain ⟨hiA, hiD⟩ := (Finset.mem_filter.mp hi).2
        have hsub : K i ∩ D ⊆ G ∪ (Y ∩ gated K A i) := by
          rintro x ⟨xK, xD⟩
          by_cases xG : x ∈ G
          · exact Or.inl xG
          · exact Or.inr ⟨⟨xD, xG⟩, hiA, xK⟩
        have hle := hiD.trans ((measureReal_mono hsub).trans (measureReal_union_le _ _))
        change μ.real G < a / 2 at hsmall
        linarith
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
        (fun _ _ _ => measureReal_nonneg)
  have hm : ∀ x ∈ Y, q * (pattern (gated K A) x).card ≤ Fintype.card B := by
    intro x hx
    apply (lt_of_not_ge _).le
    intro hbad
    apply hx.2
    refine ⟨hx.1, ?_⟩
    change many {S | S ∈ A ∧ x ∈ S} q (leaf K)
    rwa [many, gated_count]
  have hub := multiplicity μ (gated K A) (gated_measurable K hc A) hm
  have ht : (r : ℝ) * F.card < (q : ℝ) * (F.card * (a / 2)) := by
    rw [mul_left_comm (q : ℝ), mul_comm (r : ℝ)]
    exact mul_lt_mul_of_pos_left hq hf
  have hl : (Fintype.card B : ℝ) ≤ (r : ℝ) * F.card := by exact_mod_cast hn
  have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
  have hB0 : 0 ≤ (Fintype.card B : ℝ) := Nat.cast_nonneg _
  have hy : μ.real Y ≤ 1 := measureReal_le_one
  linarith only [hl, ht, mul_le_mul_of_nonneg_left hsum hq0, hub,
    mul_le_mul_of_nonneg_left hy hB0]

/-- A uniform lower bound at a frequent collection of leaves remains a lower bound
on the mass of recurrent points, at a possibly smaller membership frequency. -/
theorem many_lower (M : Mixture) (hc : All {K | IsCompact K} M) (A : Class)
    {D : Set RealCode} (hD : MeasurableSet D) {a : ℝ} {r q : ℕ}
    (hq : (r : ℝ) < q * (a / 2)) (h : many {S | S ∈ A ∧ a ≤ μ.real (S ∩ D)} r M) :
    a / 2 ≤ μ.real (D ∩ {x | many {S | S ∈ A ∧ x ∈ S} q M}) := by
  induction M with
  | leaf K => exact leaf_lower μ K hc A D hq h
  | node f ih =>
    rw [many_node_set]
    rw [All] at hc
    rw [many] at h
    let E (n : ℕ) := D ∩ {x | many {K | K ∈ A ∧ x ∈ K} q (f n)}
    let T (j : ℕ) := ⋃ n ≥ j, E n
    have ht : ∀ j, MeasurableSet (T j) := fun _ => MeasurableSet.iUnion fun n =>
      MeasurableSet.iUnion fun _ => hD.inter (measurable_many (f n) (hc n) A q)
    have ha : Antitone T := by
      intro i j hij x hx
      obtain ⟨n, hn, hx⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨n, hij.trans hn, hx⟩
    have htend : Tendsto (fun j => μ.real (T j)) atTop (𝓝 (μ.real (⋂ j, T j))) :=
      (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
        (tendsto_measure_iInter_atTop (fun n => (ht n).nullMeasurableSet)
          ha ⟨0, measure_ne_top μ _⟩)
    apply ge_of_tendsto htend
    apply Eventually.of_forall
    intro j
    obtain ⟨n, hn, hm⟩ := h j
    exact (ih n (hc n) hm).trans
      (measureReal_mono (show E n ⊆ T j from fun _ hx => mem_iUnion₂.mpr ⟨n, hn, hx⟩))

/-- Frequency against every positive compact subregion implies pointwise frequency
almost everywhere in the reservoir. -/
theorem frequent_ae (M : Mixture) (hc : All {K | IsCompact K} M)
    (A : Class) {C : Set RealCode} (hc' : IsCompact C)
    (h : ∀ D ⊆ C, IsCompact D → 0 < μ.real D →
      ∃ a : ℝ, 0 < a ∧ M.frequent {K | K ∈ A ∧ a ≤ μ.real (K ∩ D)}) :
    ∀ᵐ x ∂μ, x ∈ C → M.frequent {K | K ∈ A ∧ x ∈ K} := by
  let G := {x | M.frequent {K | K ∈ A ∧ x ∈ K}}
  have hm : MeasurableSet G := by
    have e : G = ⋃ q, {x | many {K | K ∈ A ∧ x ∈ K} q M} := by
      ext; simp [G, frequent]
    rw [e]
    exact MeasurableSet.iUnion (measurable_many M hc A)
  rw [ae_iff, show {x | ¬(x ∈ C → M.frequent {K | K ∈ A ∧ x ∈ K})} = C \ G by
    ext; simp [G]]
  by_contra hn
  obtain ⟨D, hd, hD, hp⟩ := (hc'.isClosed.measurableSet.diff hm).exists_lt_isCompact
    (pos_iff_ne_zero.mpr hn)
  obtain ⟨a, ha, r, hr⟩ := h D (hd.trans sdiff_subset) hD
    (ENNReal.toReal_pos hp.ne' (measure_ne_top μ _))
  obtain ⟨q, hq⟩ := exists_nat_gt ((r : ℝ) / (a / 2))
  have hl := many_lower μ M hc A hD.isClosed.measurableSet ((div_lt_iff₀ (half_pos ha)).mp hq) hr
  obtain ⟨x, hx, hw⟩ := nonempty_of_measureReal_ne_zero ((half_pos ha).trans_le hl).ne'
  exact (hd hx).2 ⟨q, hw⟩

end Positive_Trees.Mixture
