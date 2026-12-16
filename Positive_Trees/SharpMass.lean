module

public import Positive_Trees.RandomStep
public import Positive_Trees.Translations

@[expose] public section

namespace Positive_Trees.Sharp

open Fair List MeasureTheory

/-- A supported prefix carries positive path measure. -/
def supported (T : Tree) (w : Word) : Prop :=
  0 < μ.real ({x | Path T x} ∩ cylinder w)

theorem mem_of_supported {T : Tree} {w : Word} (hw : supported T w) : T w := by
  obtain ⟨x, hx, he⟩ := nonempty_of_measureReal_ne_zero hw.ne'
  exact (show seg x w.length = w from he) ▸ hx w.length

theorem support_sum (T : Tree) (n : ℕ) :
    μ.real {x | Path T x} ≤ ∑ w ∈ levelWords (supported T) n,
      μ.real ({x | Path T x} ∩ cylinder w) := by
  let A (w : Word) := {x | Path T x} ∩ cylinder w
  have sub : levelWords (supported T) n ⊆ levelWords T n := by
    intro w hw
    obtain ⟨hp, hl⟩ := mem_levelWords.mp hw
    exact mem_levelWords.mpr ⟨mem_of_supported hp, hl⟩
  calc
    _ ≤ μ.real (⋃ w ∈ levelWords T n, A w) := by
      refine measureReal_mono ?_ (measure_ne_top μ _)
      intro x hx
      exact Set.mem_iUnion₂.mpr ⟨seg x n, mem_levelWords.mpr ⟨hx n, seg_length _ _⟩,
        hx, mem_seg.mpr rfl⟩
    _ ≤ ∑ w ∈ levelWords T n, μ.real (A w) := measureReal_biUnion_finset_le _ _
    _ = ∑ w ∈ levelWords (supported T) n, μ.real (A w) := by
      apply (Finset.sum_subset sub ?_).symm
      intro w hw hn
      exact le_antisymm (le_of_not_gt fun hp =>
        hn (mem_levelWords.mpr ⟨hp, (mem_levelWords.mp hw).2⟩)) measureReal_nonneg

theorem support_bound (T : Tree) (n : ℕ) :
    μ.real {x | Path T x} ≤ ((levelWords (supported T) n).card : ℝ) / 2^n := by
  calc
    _ ≤ _ := support_sum T n
    _ ≤ ∑ _w ∈ levelWords (supported T) n, (1 : ℝ) / 2^n := by
      refine Finset.sum_le_sum fun w hw => ?_
      have h : μ.real ({x | Path T x} ∩ cylinder w) ≤ μ.real (cylinder w) :=
        measureReal_mono Set.inter_subset_right
      rwa [cylinder_mass, (mem_levelWords.mp hw).2] at h
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]

/-- A finite level cannot attain a non-dyadic endpoint. -/
theorem many_supported {d : ℕ} (hd : 2 ≤ d) (T : Tree)
    (h : 1 - 1 / (d : ℝ) < μ.real {x | Path T x} ∨
      (1 - 1 / (d : ℝ) ≤ μ.real {x | Path T x} ∧ ¬ ∃ r : ℕ, d = 2^r)) (n : ℕ) :
    (d - 1) * 2^n < d * (levelWords (supported T) n).card := by
  have hd₁ : 1 ≤ d := by omega
  have hd₀ : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have he : 1 - 1 / (d : ℝ) = ((d - 1 : ℕ) : ℝ) / d := by
    rw [Nat.cast_sub hd₁, Nat.cast_one, sub_div, div_self hd₀.ne']
  rw [he] at h
  have hp : 0 < (2 : ℝ)^n := pow_pos zero_lt_two _
  rcases h with h | ⟨h, hnd⟩
  · have hl := h.trans_le (support_bound T n)
    rw [div_lt_div_iff₀ hd₀ hp, mul_comm _ (d : ℝ)] at hl
    exact_mod_cast hl
  have hl := h.trans (support_bound T n)
  rw [div_le_div_iff₀ hd₀ hp, mul_comm _ (d : ℝ)] at hl
  apply lt_of_le_of_ne (by exact_mod_cast hl)
  intro hEq
  have hdvd : d ∣ (d - 1) * 2^n := ⟨_, hEq⟩
  have hdvd' : d ∣ 2^n := by
    apply (Nat.dvd_add_right hdvd).mp
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hd₁]
    exact Nat.dvd_mul_right _ _
  obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd'
  exact hnd ⟨r, hr⟩

theorem cylinder_pos (v : Word) : 0 < μ.real (cylinder v) := by
  rw [cylinder_mass]
  exact div_pos zero_lt_one (pow_pos zero_lt_two _)

theorem shift_closed {T : Tree} (hT : Closed T) (w : Word) : Closed (Translations.shift T w) := by
  intro s t hp ht
  exact hT ((List.prefix_append_right_inj w).mpr hp) ht

private theorem shift_lower {T : Tree} (hc : Closed T) (v : Word) :
    μ.real ({x | Path T x} ∩ cylinder v) / μ.real (cylinder v) ≤
      μ.real {x | Path (Translations.shift T v) x} := by
  apply measure_ge_of_levels (shift_closed hc v)
  intro n
  rw [div_le_iff₀ (cylinder_pos v), cylinder_mass, div_mul_div_comm, mul_one, mul_comm ((2 : ℝ)^n),
    ← pow_add, ← suffix_mass]
  refine measureReal_mono ?_ (measure_ne_top μ _)
  rintro x ⟨hx, hv⟩
  have hs : v <+: seg x (v.length + n) := by
    have h := seg_mono x (Nat.le_add_right v.length n)
    rwa [show seg x v.length = v from hv] at h
  obtain ⟨s, he⟩ := hs
  have hl : s.length = n := by
    have h := congrArg List.length he
    simpa using h
  have ht : Translations.shift T v s := by
    unfold Translations.shift
    rw [he]
    exact hx _
  refine Set.mem_iUnion₂.mpr ⟨s, mem_levelWords.mpr ⟨ht, hl⟩, ?_⟩
  change seg x (v ++ s).length = v ++ s
  rw [List.length_append, hl, he]

/-- Above a supported prefix, a further shift can restore any bound below one. -/
theorem restore {T : Tree} (hc : Closed T) {w : Word} (hw : supported T w)
    {q : ℝ} (hq : q < 1) :
    ∃ v : Word, w <+: v ∧ q < μ.real {x | Path (Translations.shift T v) x} := by
  have hm := (compact_paths T).isClosed.measurableSet.inter
    (cylinder_clopen w).isClosed.measurableSet
  have hε := sub_pos.mpr (max_lt hq (zero_lt_one : (0 : ℝ) < 1))
  obtain ⟨v, hv, h⟩ := density_above hm hw hε w.length
  rw [sub_sub_cancel] at h
  have hp := cylinder_pos v
  have hpos := (mul_nonneg (le_max_right q 0) hp.le).trans_lt h
  obtain ⟨x, ⟨_, hx⟩, hy⟩ := nonempty_of_measureReal_ne_zero hpos.ne'
  have he := seg_mono x hv
  rw [show seg x w.length = w from hx, show seg x v.length = v from hy] at he
  refine ⟨v, he, lt_of_lt_of_le ?_ (shift_lower hc v)⟩
  rw [lt_div_iff₀ hp]
  exact ((mul_le_mul_of_nonneg_right (le_max_left q 0) hp.le).trans_lt h).trans_le
    (measureReal_mono (Set.inter_subset_inter_left _ Set.inter_subset_left))

end Positive_Trees.Sharp
