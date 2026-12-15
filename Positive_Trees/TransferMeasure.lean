module

public import Positive_Trees.RandomStep
public import Positive_Trees.Transfer
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section

open MeasureTheory Set Filter Topology

namespace Positive_Trees.Fair

open Packet Translations Reservoir

/-- Put the paths of the suffix tree inside the specified cylinder. -/
def lifted (σ : Word) (T : Tree) : Set RealCode :=
  {y | ∃ x, Path T x ∧ y = prepend σ x}

private theorem prepend_continuous (σ : Word) : Continuous (prepend σ) := by
  apply continuous_pi
  intro i
  by_cases h : i < σ.length
  · simpa only [prepend, dite_eq_left h] using
      (continuous_const : Continuous (fun _ : RealCode => σ[i]))
  · simpa only [prepend, dite_eq_right h] using
      (continuous_apply (i - σ.length) : Continuous (fun x : RealCode => x (i - σ.length)))

theorem lifted_compact (σ : Word) (T : Tree) : IsCompact (lifted σ T) := by
  have h : lifted σ T = prepend σ '' {x | Path T x} := by
    ext y
    simp only [lifted, Set.mem_ofPred_eq, Set.mem_image, eq_comm]
  exact h.symm ▸ (compact_paths T).image (prepend_continuous σ)

private theorem prepend_mem (σ : Word) (x : RealCode) : prepend σ x ∈ cylinder σ := by
  change seg (prepend σ x) σ.length = σ
  simpa [seg] using seg_prepend σ x 0

theorem lifted_subset (σ : Word) (T : Tree) : lifted σ T ⊆ cylinder σ := by
  rintro _ ⟨x, -, rfl⟩
  exact prepend_mem σ x

private theorem exists_prepend {σ : Word} {y : RealCode} (hy : y ∈ cylinder σ) :
    ∃ x, y = prepend σ x := by
  let x : RealCode := fun i => y (i + σ.length)
  refine ⟨x, ?_⟩
  funext i
  by_cases hi : i < σ.length
  · exact seg_eq_iff.mp ((show seg y σ.length = σ from hy).trans
      (show seg (prepend σ x) σ.length = σ from prepend_mem σ x).symm) i hi
  · simp only [prepend, dite_eq_right hi, x, Nat.sub_add_cancel (Nat.le_of_not_gt hi)]

private theorem large_iff (σ : Word) (T : Tree) (n : ℕ) :
    μ.real (cylinder σ) * (3/4) ≤ μ.real (⋃ s ∈ levelWords T n, cylinder (σ ++ s)) ↔
      3 * 2^n ≤ 4 * width T n := by
  have hp : 0 < (2 : ℝ)^σ.length := pow_pos zero_lt_two _
  rw [suffix_mass, cylinder_mass, pow_add, div_mul_div_comm, one_mul,
    div_le_div_iff₀ (mul_pos hp (by norm_num)) (mul_pos hp (pow_pos zero_lt_two _)),
    mul_left_comm, mul_left_comm (width _ _ : ℝ), mul_le_mul_iff_right₀ hp,
    mul_comm (width _ _ : ℝ)]
  exact_mod_cast Iff.rfl

/-- The lower level counts survive inside the cylinder, by compact approximation. -/
theorem lifted_mass (σ : Word) {T : Tree} (ht : Program.Large T) :
    μ.real (cylinder σ) * (3/4) ≤ μ.real (lifted σ T) := by
  apply ge_of_tendsto (envelope_limit μ (lifted_compact σ T))
  apply Eventually.of_forall
  intro n
  apply ((large_iff σ T n).mpr (ht.2.1 n)).trans
  refine measureReal_mono ?_
  intro y hy
  obtain ⟨s, hs, hys⟩ := Set.mem_iUnion₂.mp hy
  obtain ⟨hs, hl⟩ := mem_levelWords.mp hs
  obtain ⟨x, hx, hxs⟩ := ht.2.2 s hs
  refine ⟨prepend σ x, ⟨x, hx, rfl⟩, ?_⟩
  have hsg : seg (prepend σ x) (σ ++ s).length = seg y (σ ++ s).length := by
    change seg y (σ ++ s).length = σ ++ s at hys
    rw [hys, List.length_append, seg_prepend, show seg x s.length = s from hxs]
  exact funext fun i => seg_eq_iff.mp hsg i (by rw [List.length_append, hl]; omega)

private theorem tree_of_compact {σ : Word} {C : Set RealCode} (hc : IsCompact C)
    (hs : C ⊆ cylinder σ) (hm : μ.real (cylinder σ) * (3/4) ≤ μ.real C) :
    ∃ T, Program.Large T ∧ lifted σ T = C := by
  let T : Tree := fun s => ∃ x, prepend σ x ∈ C ∧ x ∈ cylinder s
  have paths {x : RealCode} (hx : prepend σ x ∈ C) : Path T x :=
    fun n => ⟨x, hx, mem_seg.mpr rfl⟩
  have closure : Closed T := by
    rintro _ _ hp ⟨x, hx, hx'⟩
    exact ⟨x, hx, cyl_anti hp hx'⟩
  have pruned : ∀ s, T s → ∃ x, Path T x ∧ x ∈ cylinder s := by
    rintro s ⟨x, hx, hx'⟩
    exact ⟨x, paths hx, hx'⟩
  have he : lifted σ T = C := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      choose y hy hex using (show ∀ n, ∃ y, prepend σ y ∈ C ∧ y ∈ cylinder (seg x n) from hx)
      have ht : Tendsto y atTop (𝓝 x) := by
        apply tendsto_pi_nhds.mpr
        intro i
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_gt_atTop i] with n hn
        exact (seg_eq_iff.mp (mem_seg.mp (hex n)) i hn).symm
      exact hc.isClosed.mem_of_tendsto (((prepend_continuous σ).tendsto x).comp ht)
        (Eventually.of_forall hy)
    · intro y hy
      obtain ⟨x, rfl⟩ := exists_prepend (hs hy)
      exact ⟨x, paths hy, rfl⟩
  refine ⟨T, ⟨closure, ?_, pruned⟩, he⟩
  intro n
  apply (large_iff σ T n).mp
  refine hm.trans (measureReal_mono ?_ (measure_ne_top μ _))
  rw [← he]
  rintro _ ⟨x, hx, rfl⟩
  refine Set.mem_iUnion₂.mpr ⟨seg x n, mem_levelWords.mpr ⟨hx n, seg_length _ _⟩, ?_⟩
  change seg (prepend σ x) (σ ++ seg x n).length = σ ++ seg x n
  rw [List.length_append, seg_length, seg_prepend]

/-- The support of the restricted measure is a full-mass compact subset.
Its suffix tree is large, and its points only see positive pieces of B. -/
theorem exists_large {σ : Word} {B : Set RealCode} (hb : IsCompact B)
    (hs : B ⊆ cylinder σ) (hm : μ.real (cylinder σ) * (7/8) < μ.real B) :
    ∃ T, Program.Large T ∧ lifted σ T ⊆ B ∧
      ∀ y ∈ lifted σ T, ∀ U ∈ 𝓝 y, 0 < μ.real (B ∩ U) := by
  let C := (μ.restrict B).support
  have hc : IsCompact C := Measure.isClosed_support.isCompact
  have hsub : C ⊆ B :=
    Measure.support_subset_of_isClosed hb.isClosed (ae_restrict_mem hb.isClosed.measurableSet)
  have hnull : μ (B \ C) = 0 := by
    rw [Set.sdiff_eq, Set.inter_comm, ← Measure.restrict_apply' hb.isClosed.measurableSet]
    exact Measure.measure_compl_support
  have hmass : μ.real (cylinder σ) * (3/4) ≤ μ.real C := by
    have he : μ.real C = μ.real B := congrArg ENNReal.toReal
      (measure_eq_measure_of_null_sdiff hsub hnull)
    rw [he]
    exact (mul_le_mul_of_nonneg_left (by norm_num : (3/4 : ℝ) ≤ 7/8)
      measureReal_nonneg).trans hm.le
  obtain ⟨T, ht, he⟩ := tree_of_compact hc (hsub.trans hs) hmass
  refine ⟨T, ht, ?_⟩
  rw [he]
  refine ⟨hsub, fun y hy U hu => ?_⟩
  have hp := (Measure.mem_support_iff_forall y).mp hy U hu
  rw [Measure.restrict_apply' hb.isClosed.measurableSet, Set.inter_comm] at hp
  exact ENNReal.toReal_pos hp.ne' (measure_ne_top μ _)

end Positive_Trees.Fair
