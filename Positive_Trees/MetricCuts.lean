module

public import Positive_Trees.Content
public import Positive_Trees.Principles
public import Positive_Trees.Rank
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.MetricSpace.PiNat

public section

namespace Positive_Trees

open Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology

attribute [local instance] PiNat.metricSpace

namespace Content

open Flow

variable {T : Tree} {a b k N D : ℕ} {C : List Word}

private noncomputable def half : ℝ≥0∞ := ENNReal.ofReal (1 / 2)

private theorem half_pos : 0 < half := by
  unfold half
  positivity

private theorem half_lt_one : half < 1 := by
  unfold half
  norm_num

private theorem half_two : half * 2 = 1 := by
  unfold half
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

private theorem scale {n : ℕ} (hn : n ≤ D) :
    half ^ D * (↑(2 ^ (D - n) : ℕ) : ℝ≥0∞) = half ^ n := by
  rw [Nat.cast_pow, Nat.cast_ofNat, show half ^ D = half ^ n * half ^ (D - n) by
    rw [← pow_add, Nat.add_sub_of_le hn], mul_assoc, ← mul_pow, half_two, one_pow, mul_one]

private noncomputable def cost (a b : ℕ) (w : Word) : ℝ≥0∞ :=
  half ^ exponent a b w.length

private theorem lower_iff_cost (ha : 1 ≤ a) (hab : a ≤ b) (hc : Clears k D C) :
    Lower a b k D C ↔ half ^ k ≤ (C.map (cost a b)).sum := by
  have hs : half ^ D * ↑(C.map (weight a b D)).sum = (C.map (cost a b)).sum := by
    rw [Nat.cast_list_sum, ← List.sum_map_mul_left, List.map_map]
    congr 1
    apply List.map_congr_left
    exact fun w hw => scale ((exponent_le ha hab _).trans (hc.2 w hw))
  rw [← scale hc.1, ← hs, ENNReal.mul_le_mul_iff_right (pow_ne_zero _ half_pos.ne')
    (ENNReal.pow_ne_top (half_lt_one.trans ENNReal.one_lt_top).ne)]
  exact Nat.cast_le.symm

private theorem cost_bounds (hb : 0 < b) (a : ℕ) (w : Word) :
    cost a b w ≤ (half ^ w.length) ^ ((a : ℝ) / b) ∧
    (half ^ w.length) ^ ((a : ℝ) / b) ≤ 2 * cost a b w := by
  let n := w.length
  have hu : exponent a b n * b ≤ a * n + b - 1 := Nat.div_mul_le_self _ _
  have hl : a * n + b - 1 ≤ exponent a b n * b + b - 1 :=
    (Nat.div_le_iff_le_mul hb).mp (Nat.le_refl _)
  have hp : 0 < (b : ℝ) := by exact_mod_cast hb
  have l : (n : ℝ) * (a / (b : ℝ)) ≤ exponent a b n := by
    rw [← mul_div_assoc, div_le_iff₀ hp, mul_comm (n : ℝ)]
    exact_mod_cast (show a * n ≤ exponent a b n * b by omega)
  have u : (exponent a b n : ℝ) ≤ n * (a / (b : ℝ)) + 1 := by
    rw [← mul_div_assoc, ← sub_le_iff_le_add, le_div_iff₀ hp, sub_mul, one_mul,
      sub_le_iff_le_add, mul_comm (n : ℝ)]
    exact_mod_cast (show exponent a b n * b ≤ a * n + b by omega)
  unfold cost
  rw [← ENNReal.rpow_natCast_mul, ← ENNReal.rpow_natCast half (exponent a b w.length)]
  constructor
  · exact ENNReal.rpow_le_rpow_of_exponent_ge half_lt_one.le l
  · have h := ENNReal.rpow_le_rpow_of_exponent_ge half_lt_one.le u
    rw [ENNReal.rpow_add _ _ half_pos.ne' (half_lt_one.trans ENNReal.one_lt_top).ne,
      ENNReal.rpow_one] at h
    refine le_trans ?_ (mul_le_mul_right h 2)
    rw [mul_comm (2 : ℝ≥0∞), mul_assoc, half_two, mul_one]

private theorem cylinder_le (w : Word) : ediam (cylinder w) ≤ half ^ w.length := by
  refine ediam_le_iff.mpr fun x hx y hy => ?_
  rw [edist_dist, half, ← ENNReal.ofReal_pow (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (PiNat.mem_cylinder_iff_dist_le.mp
    (PiNat.mem_cylinder_iff.mpr (seg_eq_iff.mp (Eq.trans hx (Eq.symm hy)))))

private theorem cylinder_of_nontrivial (s : Set RealCode) (h : s.Nontrivial) :
    ∃ w : Word, s ⊆ cylinder w ∧ half ^ w.length ≤ ediam s := by
  classical
  have ex : ∃ n, ∃ x ∈ s, ∃ y ∈ s, x n ≠ y n := by
    obtain ⟨x, hx, y, hy, hn⟩ := h
    obtain ⟨n, hn⟩ := Function.ne_iff.mp hn
    exact ⟨n, x, hx, y, hy, hn⟩
  obtain ⟨x, hx, y, hy, hn⟩ := Nat.find_spec ex
  refine ⟨seg x (Nat.find ex), fun z hz => mem_seg.mpr (seg_ext fun i hi => ?_), ?_⟩
  · exact not_not.mp fun hne => Nat.find_min ex hi ⟨z, hz, x, hx, hne⟩
  · have ne : x ≠ y := fun e => hn (congrFun e _)
    have hle : PiNat.firstDiff x y ≤ Nat.find ex :=
      le_of_not_gt fun hlt => hn (PiNat.apply_eq_of_lt_firstDiff hlt)
    apply le_trans _ (edist_le_ediam_of_mem hx hy)
    rw [seg_length, edist_dist, PiNat.dist_eq_of_ne ne, half,
      ← ENNReal.ofReal_pow (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle)

private theorem ratio_pos (ha : 1 ≤ a) (hab : a ≤ b) : 0 < (a : ℝ) / b :=
  div_pos (by exact_mod_cast ha) (by exact_mod_cast ha.trans hab)

private theorem cylinder_of_set (ha : 1 ≤ a) (hab : a ≤ b)
    (s : Set RealCode) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ w : Word, s ⊆ cylinder w ∧ cost a b w ≤ ediam s ^ ((a : ℝ) / b) + ε := by
  have hq := ratio_pos ha hab
  have hb := ha.trans hab
  by_cases h : s.Nontrivial
  · obtain ⟨w, hw, hle⟩ := cylinder_of_nontrivial s h
    exact ⟨w, hw, (cost_bounds hb a w).1.trans
      ((ENNReal.rpow_le_rpow hle hq.le).trans le_self_add)⟩
  · obtain ⟨n, hn⟩ := ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (ENNReal.rpow_lt_one half_lt_one hq)).eventually_lt_const hε).exists
    obtain ⟨x, hx⟩ : ∃ x : RealCode, ∀ y ∈ s, y = x := by
      rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · exact ⟨fun _ => false, by simp⟩
      · exact ⟨x, fun _ hy => (Set.not_nontrivial_iff.mp h) hy hx⟩
    refine ⟨seg x n, fun y hy => mem_seg.mpr (congrArg (fun z => seg z n) (hx y hy)),
      (cost_bounds hb a _).1.trans ?_⟩
    rw [seg_length, ← ENNReal.rpow_natCast_mul, mul_comm (n : ℝ), ENNReal.rpow_mul_natCast]
    exact hn.le.trans le_add_self

private theorem le_cylinder_cover (ht : Closed T) (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : Bound T a b k) (w : ℕ → Word) (hw : {x | Path T x} ⊆ ⋃ i, cylinder (w i)) :
    half ^ k ≤ ∑' i, cost a b (w i) := by
  have hc : Covers T (some ∘ w) := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hw hx)
    exact ⟨i, (w i).length, congrArg some (Eq.symm hi)⟩
  obtain ⟨n, hn⟩ := (bound_iff_partial ht ha hab k).mp hb _ hc
  obtain ⟨D, hd⟩ := clears_exists k (listed (some ∘ w) n)
  have h := (lower_iff_cost ha hab hd).mp (hn D hd)
  rw [listed, List.filterMap_eq_map, List.map_map, ← List.sum_toFinset _ List.nodup_range] at h
  exact h.trans (sum_le_tsum _)

private theorem le_measure (ht : Closed T) (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : Bound T a b k) :
    half ^ k ≤ μH[(a : ℝ) / b] {x | Path T x} := by
  rw [Measure.hausdorffMeasure_apply]
  refine le_iSup₂_of_le 1 zero_lt_one (le_iInf fun s => le_iInf fun hs => le_iInf fun _ =>
    ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
  obtain ⟨δ, hp, hd⟩ := ENNReal.exists_pos_sum_of_countable'
    (ENNReal.coe_pos.mpr hε).ne' ℕ
  choose w hw hle using fun i => cylinder_of_set ha hab (s i) (hp i)
  have h : {x | Path T x} ⊆ ⋃ i, cylinder (w i) := hs.trans (Set.iUnion_mono hw)
  apply (le_cylinder_cover ht ha hab hb w h).trans
  apply (tsum_le_tsum hle).trans
  rw [tsum_add]
  refine add_le_add (tsum_le_tsum fun i => ?_) hd.le
  rcases (s i).eq_empty_or_nonempty with he | he
  · rw [he, ediam_empty, ENNReal.zero_rpow_of_pos (ratio_pos ha hab)]
    exact zero_le
  · exact le_iSup_of_le he le_rfl

private theorem cut_covers (hc : Cut T N C) :
    {x | Path T x} ⊆ ⋃ i, cylinder (C.get i) := by
  intro x hx
  obtain ⟨w, hw, hp⟩ := hc.2.2 (seg x N) (hx N) (seg_length _ _)
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hw
  exact Set.mem_iUnion.mpr ⟨i, cyl_anti hp (mem_seg.mpr rfl)⟩

private theorem cut_cost_le (ha : 1 ≤ a) (hab : a ≤ b) (C : List Word) :
    ∑ i, ediam (cylinder (C.get i)) ^ ((a : ℝ) / b) ≤ 2 * (C.map (cost a b)).sum := by
  have hs : (C.map (cost a b)).sum = ∑ i, cost a b (C.get i) := by
    rw [← List.sum_ofFn]
    change _ = (List.ofFn (cost a b ∘ C.get)).sum
    rw [← List.map_ofFn, List.ofFn_get]
  rw [hs, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    (ENNReal.rpow_le_rpow (cylinder_le _) (ratio_pos ha hab).le).trans
      (cost_bounds (ha.trans hab) a _).2

private theorem measure_zero_of_no_bound (ha : 1 ≤ a) (hab : a ≤ b)
    (h : ¬ ∃ k, Bound T a b k) :
    μH[(a : ℝ) / b] {x | Path T x} = 0 := by
  have cheap (k : ℕ) : ∃ C : List Word,
      {x | Path T x} ⊆ ⋃ i, cylinder (C.get i) ∧
      ∑ i, ediam (cylinder (C.get i)) ^ ((a : ℝ) / b) ≤ 2 * half ^ k := by
    have hk : ¬ Bound T a b k := fun hb => h ⟨k, hb⟩
    rw [bound_iff_max _ ha hab] at hk
    push Not at hk
    obtain ⟨N, C, hc, hlo⟩ := hk
    have hd : Clears k (max k N) C := ⟨Nat.le_max_left _ _,
      fun w hw => (hc.2.1 w hw).2.trans (Nat.le_max_right _ _)⟩
    have hl := mt (lower_iff_cost ha hab hd).mpr (not_le_of_gt hlo)
    exact ⟨C, cut_covers hc, (cut_cost_le ha hab C).trans
      (mul_le_mul_right (le_of_not_ge hl) 2)⟩
  choose C hc hcost using cheap
  let t (k : ℕ) (i : Fin (C k).length) := cylinder ((C k).get i)
  let r (k : ℕ) := 2 * half ^ k
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa [r] using ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one half_lt_one)
      (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
  have hq : (a : ℝ) / b ≤ 1 :=
    (div_le_one (by exact_mod_cast ha.trans hab : 0 < (b : ℝ))).mpr (by exact_mod_cast hab)
  have ht (k : ℕ) (i : Fin (C k).length) : ediam (t k i) ≤ r k := by
    have hle : ediam (t k i) ≤ 1 :=
      (cylinder_le _).trans (pow_le_one₀ zero_le half_lt_one.le)
    calc
      _ ≤ ediam (t k i) ^ ((a : ℝ) / b) := by
        simpa only [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_ge hle hq
      _ ≤ ∑ j, ediam (t k j) ^ ((a : ℝ) / b) := Finset.single_le_sum
        (f := fun j => ediam (t k j) ^ ((a : ℝ) / b)) (fun _ _ => zero_le) (Finset.mem_univ i)
      _ ≤ _ := hcost k
  have hm := Measure.hausdorffMeasure_le_liminf_sum ((a : ℝ) / b) _ _ hr t
    (Eventually.of_forall ht) (Eventually.of_forall hc)
  exact nonpos_iff_eq_zero.mp
    (hm.trans ((liminf_le_liminf (Eventually.of_forall hcost)).trans_eq hr.liminf_eq))

/-- A uniform positive lower bound on rounded cuts at exponent `a / b` exists exactly
when the path set has positive Hausdorff measure at that exponent. -/
theorem exists_bound_iff_hausdorffMeasure_pos (ht : Closed T) (ha : 1 ≤ a) (hab : a ≤ b) :
    (∃ k, Bound T a b k) ↔ 0 < μH[(a : ℝ) / b] {x | Path T x} := by
  constructor
  · rintro ⟨k, h⟩
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr (pow_ne_zero _ half_pos.ne')) (le_measure ht ha hab h)
  · exact fun hp => by_contra fun h => hp.ne' (measure_zero_of_no_bound ha hab h)

end Content

/-- The integer cut predicate characterizes positive Hausdorff dimension in the
usual Cantor metric on binary sequences. -/
theorem dimPos_iff_dimH_pos {T : Tree} (ht : Closed T) :
    DimPos T ↔ 0 < dimH {x | Path T x} := by
  constructor
  · rintro ⟨a, b, k, ha, hab, hb⟩
    let d : ℝ≥0 := ⟨(a : ℝ) / b, (Content.ratio_pos ha hab).le⟩
    have hd : 0 < (d : ℝ≥0∞) := ENNReal.coe_pos.mpr (Content.ratio_pos ha hab)
    have hm := (Content.exists_bound_iff_hausdorffMeasure_pos ht ha hab).mp ⟨k, hb⟩
    exact hd.trans_le (le_dimH_of_hausdorffMeasure_ne_zero (d := d) hm.ne')
  · intro hp
    obtain ⟨b, hb⟩ := ENNReal.exists_inv_nat_lt hp.ne'
    have h : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr fun he => by simp [he] at hb
    have hd : ↑(1 / (b : ℝ≥0)) < dimH {x | Path T x} := by
      rw [ENNReal.coe_div (by positivity), ENNReal.coe_one, ENNReal.coe_natCast, one_div]
      exact hb
    have hm := hausdorffMeasure_of_lt_dimH hd
    have hm' : 0 < μH[((1 : ℕ) : ℝ) / b] {x | Path T x} := by
      simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast] at hm
      rw [Nat.cast_one, hm]
      exact ENNReal.zero_lt_top
    obtain ⟨k, hk⟩ := (Content.exists_bound_iff_hausdorffMeasure_pos ht le_rfl h).mpr hm'
    exact ⟨1, b, k, le_rfl, h, hk⟩

end Positive_Trees
