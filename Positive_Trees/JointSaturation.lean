module

public import Positive_Trees.Saturation

@[expose] public section

namespace Positive_Trees.Sharp

open Fair MeasureTheory

/-- An exact-measure row saturates if every supported word at one level is full. -/
theorem saturated_of_full {d : ℕ} (hd : 2 ≤ d) {T : Tree}
    (hm : μ.real {x | Path T x} = 1 - 1 / (d : ℝ)) {n : ℕ}
    (h : ∀ x, supported T (seg x n) → Path T x) : saturated d T := by
  have hd₀ : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have he : 1 - 1 / (d : ℝ) = ((d - 1 : ℕ) : ℝ) / d := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, sub_div, div_self hd₀.ne']
  have hl : μ.real {x | supported T (seg x n)} ≤ μ.real {x | Path T x} :=
    measureReal_mono (fun x hx => h x hx)
  rw [level_mass, ← card_levelWords, hm, he, div_le_div_iff₀ (pow_pos zero_lt_two _) hd₀,
    mul_comm _ (d : ℝ)] at hl
  exact ⟨n, le_antisymm (by exact_mod_cast hl) (support_ge hd hm.ge n)⟩

end Positive_Trees.Sharp
