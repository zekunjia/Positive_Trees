module

public import Positive_Trees.SharpMass

@[expose] public section

namespace Positive_Trees.Sharp

open Fair MeasureTheory

/-- At level n exactly the threshold proportion of cylinders carry positive path measure. -/
def saturatedAt (d : ℕ) (T : Tree) (n : ℕ) : Prop :=
  d * (levelWords (supported T) n).card = (d - 1) * 2^n

/-- A finite level attains the lower bound on the number of supported words. -/
def saturated (d : ℕ) (T : Tree) : Prop := ∃ n, saturatedAt d T n

private theorem threshold_ratio {d : ℕ} (hd : 2 ≤ d) :
    1 - 1 / (d : ℝ) = ((d - 1 : ℕ) : ℝ) / d := by
  have hd₀ : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, sub_div, div_self hd₀.ne']

theorem support_ge {d : ℕ} (hd : 2 ≤ d) {T : Tree}
    (hm : 1 - 1 / (d : ℝ) ≤ μ.real {x | Path T x}) (n : ℕ) :
    (d - 1) * 2^n ≤ d * (levelWords (supported T) n).card := by
  have hd₀ : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have h := hm.trans (support_bound T n)
  rw [threshold_ratio hd, div_le_div_iff₀ hd₀ (pow_pos zero_lt_two _), mul_comm _ (d : ℝ)] at h
  exact_mod_cast h

private theorem threshold_eq {d n : ℕ} (hd : 2 ≤ d) {T : Tree} (hs : saturatedAt d T n) :
    ((levelWords (supported T) n).card : ℝ) / 2^n = 1 - 1 / (d : ℝ) := by
  have hd₀ : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  rw [threshold_ratio hd, div_eq_div_iff (pow_pos zero_lt_two _).ne' hd₀.ne', mul_comm _ (d : ℝ)]
  unfold saturatedAt at hs
  exact_mod_cast hs

theorem measure_of_saturated {d : ℕ} (hd : 2 ≤ d) {T : Tree}
    (hm : 1 - 1 / (d : ℝ) ≤ μ.real {x | Path T x}) (hs : saturated d T) :
    μ.real {x | Path T x} = 1 - 1 / (d : ℝ) := by
  obtain ⟨n, hn⟩ := hs
  exact le_antisymm ((support_bound T n).trans_eq (threshold_eq hd hn)) hm

private theorem loss {T : Tree} {v : Word} (hv : ¬T v)
    {A : Set RealCode} (ha : cylinder v ⊆ A) :
    μ.real ({x | Path T x} ∩ A) < μ.real A := by
  have hsub : {x | Path T x} ∩ A ⊆ A \ cylinder v := by
    rintro x ⟨hx, hA⟩
    exact ⟨hA, fun h => hv ((show seg x v.length = v from h) ▸ hx v.length)⟩
  apply lt_of_le_of_lt (measureReal_mono hsub)
  rw [measureReal_sdiff ha (cylinder_clopen _).isClosed.measurableSet]
  exact sub_lt_self _ (cylinder_pos v)

/-- At a saturated level every supported cylinder is contained in the path set. -/
theorem full_of_saturated {d : ℕ} (hd : 2 ≤ d) {T : Tree}
    (hm : 1 - 1 / (d : ℝ) ≤ μ.real {x | Path T x}) {n : ℕ} (hs : saturatedAt d T n)
    {w : Word} (hw : w.length = n) (hp : supported T w) : ∀ v : Word, w <+: v → T v := by
  intro v hv
  by_contra hn
  apply hm.not_gt
  calc
    _ ≤ _ := support_sum T n
    _ < ∑ _u ∈ levelWords (supported T) n, (1 : ℝ) / 2^n := by
      refine Finset.sum_lt_sum (fun u hu => ?_) ⟨w, mem_levelWords.mpr ⟨hp, hw⟩, ?_⟩
      · have h : μ.real ({x | Path T x} ∩ cylinder u) ≤ μ.real (cylinder u) :=
          measureReal_mono Set.inter_subset_right
        rwa [cylinder_mass, (mem_levelWords.mp hu).2] at h
      · simpa only [cylinder_mass, hw] using loss hn (cyl_anti hv)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, threshold_eq hd hs]

theorem full_iff (T : Tree) : μ.real {x | Path T x} = 1 ↔ ∀ w, T w := by
  constructor
  · intro hm w
    by_contra hn
    have hl := loss hn (Set.subset_univ _)
    rw [Set.inter_univ, probReal_univ, hm] at hl
    exact lt_irrefl _ hl
  · intro ht
    rw [show {x | Path T x} = Set.univ by ext x; simp [Path, ht], probReal_univ]

end Positive_Trees.Sharp
