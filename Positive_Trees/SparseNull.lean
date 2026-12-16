module

public import Positive_Trees.VariableBits
public import Positive_Trees.OutputMeasure
import Mathlib.Topology.MetricSpace.PiNat

public section

namespace Positive_Trees.BoundedUse

open Fair MeasureTheory

private theorem small_ratio {m k c : ℕ} (h : m ≤ k) :
    (2 : ℝ)^m / 2^(k+c) ≤ (1 / 2 : ℝ)^c := by
  rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_add]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h) (by positivity)

private theorem range_null {L N : RealCode} (hs : ¬ HasBoundedSubset L N)
    (p : PrefixDecoder) : μ (closure (decoderRange L N p)) = 0 := by
  apply (measureReal_eq_zero_iff).mp
  by_contra h
  have pos := lt_of_le_of_ne measureReal_nonneg (Ne.symm h)
  obtain ⟨c,hc⟩ := exists_pow_lt_of_lt_one pos (show (1 : ℝ) / 2 < 1 by norm_num)
  let D : RealCode := fun i => N i && !(L i)
  apply hs
  refine ⟨D, fun i hi => by simpa [D] using hi, _,
    p.1.property.comp (Primrec.nat_add.comp .id (.const c)).to_comp, fun k => ?_⟩
  apply at_rank
  by_contra! hle
  exact hc.not_ge ((decoderRange_bound L N p (k+c)).trans (small_ratio hle))

private theorem null_nowhere_dense {S : Set RealCode} (h : μ (closure S) = 0) :
    IsNowhereDense (closure S) := by
  apply isClosed_closure.isNowhereDense_iff.mpr
  apply Set.not_nonempty_iff_eq_empty.mp
  rintro ⟨y,hy⟩
  obtain ⟨_, ⟨x,n,rfl⟩, _, hs⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open
      hy isOpen_interior
  have sub : Positive_Trees.cylinder (seg x n) ⊆ closure S :=
    fun _ hx => interior_subset (hs (PiNat.mem_cylinder_iff.mpr (seg_eq_iff.mp (mem_seg.mp hx))))
  have zero := (measureReal_eq_zero_iff).mpr (measure_mono_null sub h)
  rw [cylinder_mass] at zero
  exact (by positivity : 0 < (1 : ℝ) / 2^(seg x n).length).ne zero.symm

/-- If no infinite subset of the free positions has computably bounded enumeration,
all weak truth-table outputs of separators together form a null meagre set. -/
theorem wttOutputs_null_meagre {L N : RealCode} (hs : ¬ HasBoundedSubset L N) :
    μ (wttOutputs L N) = 0 ∧ IsMeagre (wttOutputs L N) := by
  have : Countable PrefixDecoder := countable_decoders Word
  have sub : wttOutputs L N ⊆ ⋃ p, closure (decoderRange L N p) := by
    rintro Y ⟨X,hl,hn,hw⟩
    obtain ⟨u,hu,f,hf,h⟩ := prefix_decoder hw
    exact Set.mem_iUnion.mpr ⟨(⟨u,hu⟩, ⟨f,hf⟩), subset_closure ⟨X,hl,hn,h⟩⟩
  exact ⟨measure_mono_null sub (measure_iUnion_null (range_null hs)),
    IsMeagre.mono sub (isMeagre_iUnion fun p => (null_nowhere_dense (range_null hs p)).isMeagre)⟩

end Positive_Trees.BoundedUse
