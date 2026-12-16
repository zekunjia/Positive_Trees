module

public import Positive_Trees.FairMeasure
public import Positive_Trees.RandomInvariant
public import Positive_Trees.PrefixFamily

@[expose] public section

namespace Positive_Trees

open MeasureTheory Set Filter Topology

namespace Fair

/-- Count the finite level after a prescribed prefix in fair-coin measure. -/
theorem suffix_mass (T : Tree) (w : Word) (n : ℕ) :
    μ.real (⋃ s ∈ levelWords T n, cylinder (w ++ s)) =
      (width T n : ℝ) / 2^(w.length + n) := by
  classical
  have hd : Set.PairwiseDisjoint (↑(levelWords T n)) (fun s => cylinder (w ++ s)) := by
    intro x hx y hy hxy
    have h₁ := (mem_levelWords.mp hx).2
    have h₂ := (mem_levelWords.mp hy).2
    apply Set.disjoint_left.mpr
    intro z hz hz'
    change seg z (w ++ x).length = w ++ x at hz
    change seg z (w ++ y).length = w ++ y at hz'
    rw [List.length_append, h₁] at hz
    rw [List.length_append, h₂] at hz'
    exact hxy (List.append_cancel_left (hz.symm.trans hz'))
  rw [measureReal_biUnion_finset hd (fun s _ => (cylinder_clopen _).isClosed.measurableSet)]
  calc
    _ = ∑ _s ∈ levelWords T n, 1 / (2 : ℝ)^(w.length + n) := by
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [cylinder_mass, List.length_append, (mem_levelWords.mp hs).2]
    _ = _ := by
      rw [Finset.sum_const, card_levelWords, nsmul_eq_mul, ← mul_div_assoc, mul_one]

theorem level_mass (T : Tree) (n : ℕ) :
    μ.real {x | T (seg x n)} = (width T n : ℝ) / 2^n := by
  have he : {x | T (seg x n)} = ⋃ s ∈ levelWords T n, cylinder ([] ++ s) := by
    ext x
    constructor
    · intro hx
      exact Set.mem_biUnion (mem_levelWords.mpr ⟨hx, seg_length x n⟩)
        (show x ∈ cylinder ([] ++ seg x n) by simp)
    · intro hx
      obtain ⟨s, h⟩ := Set.mem_iUnion.mp hx
      obtain ⟨hs, h⟩ := Set.mem_iUnion.mp h
      obtain ⟨ht, hl⟩ := mem_levelWords.mp hs
      change seg x ([] ++ s).length = [] ++ s at h
      simp only [List.nil_append, hl] at h
      exact show T (seg x n) by rwa [h]
  rw [he, suffix_mass]
  simp

theorem closed_level (T : Tree) (n : ℕ) : IsClosed {x | T (seg x n)} := by
  let f : RealCode → (Fin n → Bool) := fun x i => x i
  exact (isClosed_discrete {v : Fin n → Bool | T (List.ofFn v)}).preimage
    (show Continuous f from continuous_pi fun i => continuous_apply (i : ℕ))

theorem compact_paths (T : Tree) : IsCompact {x | Path T x} := by
  rw [show {x | Path T x} = ⋂ n, {x | T (seg x n)} by ext x; simp [Path]]
  exact (isClosed_iInter (closed_level T)).isCompact

/-- All level lower bounds pass to the decreasing intersection. -/
theorem measure_ge_of_levels {T : Tree} (ht : Closed T) {q : ℝ}
    (h : ∀ n, q ≤ (width T n : ℝ) / 2^n) : q ≤ μ.real {x | Path T x} := by
  let Y (n : ℕ) := {x | T (seg x n)}
  have anti : Antitone Y := fun _ _ h x hx => ht (seg_mono x h) hx
  have hl : Tendsto (fun n => μ.real (Y n)) atTop (𝓝 (μ.real (⋂ n, Y n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_iInter_atTop (fun n => (closed_level T n).measurableSet.nullMeasurableSet)
        anti ⟨0, measure_ne_top μ _⟩)
  rw [show {x | Path T x} = ⋂ n, Y n by ext x; simp [Path, Y]]
  apply ge_of_tendsto hl
  exact Eventually.of_forall fun n => by simpa only [Y, level_mass] using h n

/-- A positive closed binary tree has a path set of positive fair-coin measure. -/
theorem positive {T : Tree} (ht : Closed T) (hp : Positive T) :
    0 < μ.real {x | Path T x} := by
  obtain ⟨k, hk⟩ := hp
  have hpos : 0 < (2 : ℝ)^k := pow_pos zero_lt_two _
  apply lt_of_lt_of_le (div_pos zero_lt_one hpos)
  apply measure_ge_of_levels ht
  intro n
  rw [div_le_div_iff₀ hpos (pow_pos zero_lt_two _), one_mul, mul_comm]
  exact_mod_cast hk n

end Fair

namespace RandomInvariant

open Fair Packet

variable {O : Tapes}

private def atLevel (e : Program O) (w : Word) (V : Set RealCode) (n : ℕ) : Set RealCode :=
  {x | x ∈ cylinder w ∧ e.box (seg x (w.length + n)) V}

private theorem atLevel_eq (e : Program O) (w : Word) (V : Set RealCode) (n : ℕ) :
    atLevel e w V n =
      ⋃ s ∈ levelWords (fun s => e.box (w ++ s) V) n, cylinder (w ++ s) := by
  ext x
  constructor
  · rintro ⟨hw, hb⟩
    let s := (seg x (w.length + n)).drop w.length
    have hl : s.length = n := by simp [s]
    have he : w ++ s = seg x (w.length + n) := by
      have htake := Program.seg_take x (Nat.le_add_right w.length n)
      rw [show seg x w.length = w from hw] at htake
      have heq := List.take_append_drop w.length (seg x (w.length + n))
      rw [htake] at heq
      exact heq
    apply Set.mem_biUnion (mem_levelWords.mpr
      (show e.box (w ++ s) V ∧ s.length = n from ⟨by rwa [he], hl⟩))
    change seg x (w ++ s).length = w ++ s
    rw [List.length_append, hl, he]
  · intro hx
    obtain ⟨s, h⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hs, hh⟩ := Set.mem_iUnion.mp h
    obtain ⟨hb, hl⟩ := mem_levelWords.mp hs
    refine ⟨cyl_anti (List.prefix_append w s) hh, ?_⟩
    change seg x (w ++ s).length = w ++ s at hh
    rw [List.length_append, hl] at hh
    rwa [hh]

private theorem atLevel_iff (e : Program O) (w : Word) (V : Set RealCode) (n : ℕ) :
    μ.real (cylinder w) / 2 < μ.real (atLevel e w V n) ↔
      2^n < 2 * width (fun s => e.box (w ++ s) V) n := by
  rw [atLevel_eq, suffix_mass, cylinder_mass, div_div, pow_add,
    div_lt_div_iff₀ (mul_pos (pow_pos zero_lt_two _) zero_lt_two)
      (mul_pos (pow_pos zero_lt_two _) (pow_pos zero_lt_two _)), one_mul,
    mul_comm (width _ n : ℝ), mul_assoc]
  rw [mul_lt_mul_iff_right₀ (pow_pos (show (0 : ℝ) < 2 from zero_lt_two) _)]
  exact_mod_cast Iff.rfl

private theorem atLevel_mono (hr : RealTapes O) (e : Program O) (w : Word)
    (V : Set RealCode) : Monotone (atLevel e w V) := by
  intro i j hij x hx
  exact ⟨hx.1, Program.box_mono hr (seg_mono x (Nat.add_le_add_left hij _)) hx.2⟩

private theorem atLevel_union (hr : RealTapes O) (e : Program O) (w : Word)
    (V : Set RealCode) :
    (⋃ n, atLevel e w V n) = {x | x ∈ cylinder w ∧ e.canonical x V} := by
  ext x
  rw [Set.mem_iUnion, Set.mem_ofPred_eq, Program.canonical_box_iff hr]
  constructor
  · rintro ⟨n, hw, h⟩
    exact ⟨hw, w.length + n, h⟩
  · rintro ⟨hw, n, h⟩
    exact ⟨n, hw, Program.box_mono hr (seg_mono x (Nat.le_add_left n w.length)) h⟩

/-- A strict majority in the fresh-tape event is witnessed on a single
finite suffix level, giving the effective version of the measure test. -/
theorem majority_eq (hr : RealTapes O) (e : Program O) (w : Word) :
    majority μ e (cylinder w) = e.majority w := by
  funext V
  apply propext
  unfold majority Program.majority
  rw [← atLevel_union hr]
  constructor
  · intro h
    have ht : Tendsto (fun n => μ.real (atLevel e w V n)) atTop
        (𝓝 (μ.real (⋃ n, atLevel e w V n))) :=
      (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
        (tendsto_measure_iUnion_atTop (atLevel_mono hr e w V))
    obtain ⟨n, hn⟩ := (ht.eventually (lt_mem_nhds h)).exists
    exact ⟨n, (atLevel_iff e w V n).mp hn⟩
  · rintro ⟨n, hn⟩
    exact lt_of_lt_of_le ((atLevel_iff e w V n).mpr hn)
      (measureReal_mono (Set.subset_iUnion _ n))

theorem step {S : Tree} {d : ℕ} (ho : O.Finite) (hr : RealTapes O) (hi : invariant S d O) :
    ∀ᵐ x ∂μ, invariant S d (insert (tape x) O) := by
  apply preserve μ ho.countable hi
  · intro A hm hp
    obtain ⟨w, hw⟩ := Fair.density hm hp (show (0 : ℝ) < 1 / 8 by norm_num)
    refine ⟨w, ?_⟩
    rw [Set.inter_comm]
    linarith
  · intro e w
    rw [majority_eq hr]
    exact Program.majority_enumerable hr e w

end RandomInvariant

end Positive_Trees
