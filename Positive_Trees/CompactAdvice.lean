module

public import Positive_Trees.SharpMass
import all Positive_Trees.SharpBoxes

public section

namespace Positive_Trees

open Fair Filter MeasureTheory Sharp Topology

private theorem common_prefix {k : ℕ} (hk : 2 ≤ k) (hnd : ¬ ∃ r : ℕ, k = 2^r)
    (T : Fin k → Tree) (hm : ∀ i, 1 - 1 / (k : ℝ) ≤ μ.real {x | Path (T i) x}) :
    InfiniteTree (fun w => ∀ i, T i w) := by
  classical
  intro n
  let A (i : ℕ) := if h : i < k then (levelWords (supported (T ⟨i, h⟩)) n).toList else []
  have hA (i : ℕ) (hi : i < k) : large k n (A i) := by
    have ht : levelWords (fun w => w ∈ A i) n = levelWords (supported (T ⟨i, hi⟩)) n := by
      ext w
      simp [mem_levelWords, A, hi]
    rw [large, ← card_levelWords, ht]
    exact many_supported hk _ (Or.inr ⟨hm _, hnd⟩) n
  obtain ⟨w, hw, ha⟩ := common_word hk A hA
  refine ⟨w, fun i => mem_of_supported ?_, hw⟩
  have h := ha i i.isLt
  simpa [A, i.isLt, mem_levelWords, hw] using h

/-- For k ≥ 2 not a power of two, any k compact sets of fair-coin measure
at least 1 − 1/k have a common point. -/
theorem compact_advice_intersection {k : ℕ} (hk : 2 ≤ k) (hnd : ¬ ∃ r : ℕ, k = 2^r)
    (K : Fin k → Set RealCode) (hc : ∀ i, IsCompact (K i))
    (hm : ∀ i, 1 - 1 / (k : ℝ) ≤ μ.real (K i)) :
    ∃ x, ∀ i, x ∈ K i := by
  let T (i : Fin k) : Tree := fun w => ∃ x ∈ K i, x ∈ cylinder w
  have closed : Closed (fun w => ∀ i, T i w) := by
    intro s t hp ht i
    obtain ⟨x, hx, hx'⟩ := ht i
    exact ⟨x, hx, cyl_anti hp hx'⟩
  have sub (i) : K i ⊆ {x | Path (T i) x} := fun x hx n => ⟨x, hx, mem_seg.mpr rfl⟩
  obtain ⟨x, hx⟩ := infinite_path closed (common_prefix hk hnd T
    (fun i => (hm i).trans (measureReal_mono (sub i))))
  refine ⟨x, fun i => ?_⟩
  choose y hy hseg using (show ∀ n, ∃ y ∈ K i, y ∈ cylinder (seg x n) from fun n => hx n i)
  have hlim : Tendsto y atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop j] with n hn
    exact (seg_eq_iff.mp (mem_seg.mp (hseg n)) j hn).symm
  exact (hc i).isClosed.mem_of_tendsto hlim (Eventually.of_forall hy)

end Positive_Trees
