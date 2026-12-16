module

public import Positive_Trees.SparseNull
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.MetricSpace.PiNat

public section

namespace Positive_Trees.BoundedUse

open Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology

attribute [local instance] PiNat.metricSpace

private theorem cylinder_diam (x : RealCode) (n : ℕ) :
    ediam (cylinder (seg x n)) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
  refine ediam_le_iff.mpr fun y hy z hz => ?_
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (PiNat.mem_cylinder_iff_dist_le.mp
    (PiNat.mem_cylinder_iff.mpr (seg_eq_iff.mp ((mem_seg.mp hy).trans (mem_seg.mp hz).symm))))

private theorem cover_cost {d : ℝ} (hd : 0 < d) {r n : ℕ} (hr : r ≤ (n : ℝ) * d)
    (y : Fin (2 ^ r) → RealCode) :
    ∑ a, ediam (cylinder (seg (y a) n)) ^ d ≤ 1 := by
  have base : ENNReal.ofReal (1 / 2) ≤ 1 := by simp
  calc
    _ ≤ ∑ _a : Fin (2 ^ r), (ENNReal.ofReal (1 / 2)) ^ r := by
      refine Finset.sum_le_sum fun a _ => ?_
      apply (ENNReal.rpow_le_rpow (cylinder_diam (y a) n) hd.le).trans
      rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2), ← ENNReal.rpow_natCast_mul,
        ← ENNReal.rpow_natCast _ r]
      exact ENNReal.rpow_le_rpow_of_exponent_ge base hr
    _ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat, ← mul_pow]
      have eq : (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 1 := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
      rw [eq, one_pow]

/-- With finite or hyperimmune free positions the closure of each prefix decoder's
range has Hausdorff dimension zero in the usual Cantor metric. -/
theorem decoderRange_dimH_zero {L N : RealCode} (hs : ¬ HasBoundedSubset L N)
    (p : PrefixDecoder) : dimH (closure (decoderRange L N p)) = 0 := by
  refine nonpos_iff_eq_zero.mp (dimH_le fun d htop => ?_)
  by_contra! h
  have hd : 0 < (d : ℝ) := by exact_mod_cast (ENNReal.coe_pos.mp h)
  obtain ⟨m,hm⟩ := exists_nat_gt (1 / (d : ℝ))
  have hmul := (div_lt_iff₀ hd).mp hm
  let r (n : ℕ) := ((seg (fun i => N i && !(L i)) (p.1.val n)).filter id).length
  have sparse (c : ℕ) : ∃ j, r (j*m+c) ≤ j :=
    sparse_use hs p (Primrec.nat_add.comp (Primrec.nat_mul.comp .id (.const m))
      (.const c)).to_comp
  choose j hj using sparse
  let n (c : ℕ) := j c * m + c
  choose y hy using fun c => decoderRange_cover L N p (n c)
  let t (c : ℕ) (a : Fin (2 ^ r (n c))) := cylinder (seg (y c a) (n c))
  have ht (c : ℕ) (a) : ediam (t c a) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ c) :=
    (cylinder_diam _ _).trans (ENNReal.ofReal_le_ofReal
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left _ _)))
  have tend : Tendsto (fun c : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ c)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  have cost (c : ℕ) : ∑ a, ediam (t c a) ^ (d : ℝ) ≤ 1 := by
    apply cover_cost hd _ (y c)
    calc
      (r (n c) : ℝ) ≤ j c := by exact_mod_cast hj c
      _ ≤ (j c : ℝ) * (m * (d : ℝ)) := le_mul_of_one_le_right (by positivity) hmul.le
      _ ≤ (n c : ℝ) * (d : ℝ) := by
        rw [← mul_assoc, ← Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right (j c * m) c) hd.le
  have bound := Measure.hausdorffMeasure_le_liminf_sum (d : ℝ) _ _ tend t
    (Eventually.of_forall ht) (Eventually.of_forall hy)
  have le := bound.trans (liminf_le_of_frequently_le' (Eventually.of_forall cost).frequently)
  exact (ne_of_lt (le.trans_lt ENNReal.one_lt_top)) htop

/-- If the free positions are finite or hyperimmune, the set of all weak truth-table
outputs of separators has Hausdorff dimension zero in the usual Cantor metric. -/
theorem wttOutputs_dimH_zero {L N : RealCode} (hs : ¬ HasBoundedSubset L N) :
    dimH (wttOutputs L N) = 0 := by
  have : Countable PrefixDecoder := countable_decoders Word
  apply nonpos_iff_eq_zero.mp
  apply (dimH_mono (wttOutputs_subset L N)).trans
  rw [dimH_iUnion]
  exact iSup_le fun p => (decoderRange_dimH_zero hs p).le

end Positive_Trees.BoundedUse
