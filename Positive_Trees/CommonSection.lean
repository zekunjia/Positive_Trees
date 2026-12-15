module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Positive_Trees.Basic

@[expose] public section

namespace Positive_Trees.CommonSection

open MeasureTheory

variable {B : Type*} [Fintype B]

section Counting

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- For a probability distribution on subsets, average occupancy at least
`a` implies mass at least `a/2` on patterns occupying at least an `a/2` fraction. -/
theorem fractional_count [Nonempty B] (p : Finset B → R) (hn : ∀ I, 0 ≤ p I)
    (ht : ∑ I, p I = 1) {a : R} (ha : 0 < a)
    (hm : a * Fintype.card B ≤ ∑ I, (I.card : R) * p I) :
    a / 2 ≤ ∑ I, if a / 2 * Fintype.card B ≤ (I.card : R) then p I else 0 := by
  let n : R := Fintype.card B
  have hn₀ : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let q (I : Finset B) := if a / 2 * n ≤ (I.card : R) then p I else 0
  have step (I : Finset B) : (I.card : R) * p I ≤ a / 2 * n * p I + n * q I := by
    unfold q
    split
    · have h : (I.card : R) ≤ n := Nat.cast_le.mpr (Finset.card_le_univ _)
      exact le_add_of_nonneg_of_le (mul_nonneg (mul_nonneg (half_pos ha).le hn₀.le)
        (hn I)) (mul_le_mul_of_nonneg_right h (hn I))
    · rename_i h
      rw [mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_right (le_of_not_ge h) (hn I)
  have h := hm.trans (Finset.sum_le_sum (fun I _ => step I))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ht, mul_one] at h
  change a * n ≤ _ at h
  change a / 2 ≤ ∑ I, q I
  apply le_of_mul_le_mul_left _ hn₀
  linarith

end Counting

section Pigeonhole

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- One exact membership pattern occupies at least its share of this mass. -/
theorem pattern_bound [Nonempty B] (p : Finset B → R) (hn : ∀ I, 0 ≤ p I)
    (ht : ∑ I, p I = 1) {a : R} (ha : 0 < a)
    (hm : a * Fintype.card B ≤ ∑ I, (I.card : R) * p I) :
    ∃ I : Finset B, a / 2 * Fintype.card B ≤ (I.card : R) ∧
      a / 2 / 2 ^ Fintype.card B ≤ p I := by
  have h := fractional_count p hn ht ha hm
  have hpos : (0 : R) < 2 ^ Fintype.card B := pow_pos zero_lt_two _
  have hp : 0 < a / 2 / 2 ^ Fintype.card B := div_pos (half_pos ha) hpos
  by_contra! hb
  have hlt : (∑ I : Finset B, if a / 2 * Fintype.card B ≤ (I.card : R) then p I else 0)
      < ∑ _I : Finset B, a / 2 / 2 ^ Fintype.card B := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro I _
    split
    · exact hb I ‹_›
    · exact hp
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ hpos.ne'] at hlt
  exact (not_lt_of_ge h) hlt

end Pigeonhole

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  (K : B → Set X)

/-- Exact membership pattern of a point in the finite family. -/
noncomputable def pattern (x : X) : Finset B := by
  classical
  exact Finset.univ.filter (fun i => x ∈ K i)

omit [MeasurableSpace X] in
@[simp] theorem mem_pattern (x : X) (i : B) : i ∈ pattern K x ↔ x ∈ K i := by
  classical
  simp [pattern]

theorem measurable_pattern (hK : ∀ i, MeasurableSet (K i)) (I : Finset B) :
    MeasurableSet (pattern K ⁻¹' {I}) := by
  classical
  have eq : pattern K ⁻¹' {I} = ⋂ i, if i ∈ I then K i else (K i)ᶜ := by
    ext x
    rw [Set.mem_preimage, Set.mem_singleton_iff, Finset.ext_iff, Set.mem_iInter]
    apply forall_congr'
    intro i
    by_cases hi : i ∈ I <;> simp [hi]
  rw [eq]
  apply MeasurableSet.iInter
  intro i
  split
  · exact hK i
  · exact (hK i).compl

theorem pattern_total (hK : ∀ i, MeasurableSet (K i)) :
    (∑ I, μ.real (pattern K ⁻¹' {I})) = μ.real Set.univ := by
  rw [sum_measureReal_preimage_singleton Finset.univ
    (fun I _ => measurable_pattern K hK I)]
  simp

/-- Double counting the powerset diagram by rows and by exact patterns. -/
theorem pattern_sum (hK : ∀ i, MeasurableSet (K i)) :
    (∑ i, μ.real (K i)) = ∑ I, (I.card : ℝ) * μ.real (pattern K ⁻¹' {I}) := by
  classical
  have he (i : B) : μ.real (K i) = ∑ I : Finset B,
      if i ∈ I then μ.real (pattern K ⁻¹' {I}) else 0 := by
    rw [← Finset.sum_filter,
      sum_measureReal_preimage_singleton _ (fun I _ => measurable_pattern K hK I)]
    congr 1
    ext
    simp
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I _
  rw [← Finset.sum_filter]
  have eq : Finset.univ.filter (fun i => i ∈ I) = I := by ext; simp
  rw [eq, Finset.sum_const, nsmul_eq_mul]

theorem exists_common_measurable [Nonempty B] [IsProbabilityMeasure μ]
    (hK : ∀ i, MeasurableSet (K i)) {a : ℝ} (ha : 0 < a) (hm : ∀ i, a ≤ μ.real (K i)) :
    ∃ I : Finset B, a / 2 * Fintype.card B ≤ (I.card : ℝ) ∧
      a / 2 / 2 ^ Fintype.card B ≤ μ.real (⋂ i ∈ I, K i) := by
  let p (I : Finset B) := μ.real (pattern K ⁻¹' {I})
  have ht : ∑ I, p I = 1 := (pattern_total μ K hK).trans probReal_univ
  have hsum : a * Fintype.card B ≤ ∑ I, (I.card : ℝ) * p I := by
    rw [← pattern_sum μ K hK]
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => hm i)
  obtain ⟨I, hi, hp⟩ := pattern_bound p (fun _ => measureReal_nonneg) ht ha hsum
  refine ⟨I, hi, hp.trans (measureReal_mono ?_)⟩
  intro x hx
  have he : pattern K x = I := hx
  refine Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun h => ?_
  exact (mem_pattern K x i).mp (he.symm ▸ h)

/-- Double counting with a pointwise multiplicity bound on a set `Y`.
Neither the bound nor its use requires integrating indicator functions. -/
theorem multiplicity (hK : ∀ i, MeasurableSet (K i)) {Y : Set X}
    {p q : ℕ} (h : ∀ x ∈ Y, q * (pattern K x).card ≤ p) :
    (q : ℝ) * ∑ i, μ.real (Y ∩ K i) ≤ (p : ℝ) * μ.real Y := by
  let ν := μ.restrict Y
  have re (i : B) : μ.real (Y ∩ K i) = ν.real (K i) := by
    rw [Set.inter_comm, ← measureReal_restrict_apply (hK i)]
  simp_rw [re]
  have tot : μ.real Y = ∑ I, ν.real (pattern K ⁻¹' {I}) := by
    rw [pattern_total ν K hK]
    exact (measureReal_restrict_apply_univ Y).symm
  rw [pattern_sum ν K hK, tot, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun I _ => ?_
  rw [← mul_assoc]
  by_cases hz : ν.real (pattern K ⁻¹' {I}) = 0
  · simp [hz]
  have hne : μ.real ((pattern K ⁻¹' {I}) ∩ Y) ≠ 0 := by
    rwa [← measureReal_restrict_apply (measurable_pattern K hK I)]
  obtain ⟨x, hx, hy⟩ := nonempty_of_measureReal_ne_zero hne
  have hp := h x hy
  rw [show pattern K x = I from hx] at hp
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp) measureReal_nonneg

/-- Compact sections of common mass admit a common intersection for a
fixed fraction of the indices, with an explicit lower bound on its mass. -/
theorem exists_common [Nonempty B] (μ : Measure RealCode) [IsProbabilityMeasure μ]
    (K : B → Set RealCode) (hc : ∀ i, IsCompact (K i)) {a : ℝ}
    (ha : 0 < a) (hm : ∀ i, a ≤ μ.real (K i)) :
    ∃ I : Finset B, a / 2 * Fintype.card B ≤ (I.card : ℝ) ∧
      a / 2 / 2 ^ Fintype.card B ≤ μ.real (⋂ i ∈ I, K i) :=
  exists_common_measurable μ K (fun i => (hc i).measurableSet) ha hm

end Positive_Trees.CommonSection
